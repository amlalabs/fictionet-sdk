import RfcFormTcpCalls.Bridge

/-! # The last three rules of the call form, kept together

`form` ends with the rule on path limits (`PathLimitOk`), the rule on a RECEIVE
the host refuses by itself (`HostReceiveRefusedOk`) and the rule on a RELEASE
without its CLOSE (`ReleaseClosesOk`). All read the log only before the event
they judge, so nearly every step of the host keeps them the same way:
`lastRulesOk_append` asks only that what is added is no size refusal, refuses
no RECEIVE and releases no open connection without the CLOSE. -/

open Machines

namespace TcpProtoSpec
namespace HostCalls

open HostForm

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
  {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
  {settled : Nat → Nat → Prop}

/-- The last three rules of `form`, with every name settled unless `settled` says
which. -/
abbrev LastRulesOk (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (log : List (CallsEv Message)) (cookies : Option Cookie.Tag)
    (settled : Nat → Nat → Prop := fun _ _ => True) : Prop :=
  PathLimitOk cfgOf secret tolPpm cfg log cookies ∧
    HostReceiveRefusedOk log settled ∧
    ReleaseClosesOk cfgOf secret tolPpm cfg log cookies

/-- An event with no RECEIVE the host refuses by itself and no RELEASE without
its CLOSE. -/
def CallsEv.callQuiet : CallsEv Message → Bool
  | .hostRefused _ (.call _ .receive) _ => false
  | .release _ _ startsClose => startsClose
  | .host (.conn _ ⟨_, _, .entry (.user _ .release)⟩) => false
  | _ => true

theorem CallsEv.receiveQuiet_of_callQuiet {e : CallsEv Message} (quiet : e.callQuiet = true) :
    e.receiveQuiet = true := by
  unfold CallsEv.receiveQuiet
  split
  · exact quiet
  · rfl

theorem CallsEv.no_release_of_callQuiet {e : CallsEv Message} (quiet : e.callQuiet = true) {t nm : Nat}
    {x : Tagged Message} (alone : toHostLog [e] = [.conn nm x]) : x.ev ≠ .entry (.user t .release) := by
  intro release
  obtain ⟨_, _, _⟩ := x
  cases release
  cases e with
  | host => cases alone; cases quiet
  | release _ _ startsClose => cases startsClose <;> cases alone; cases quiet
  | unsentSeg _ _ _ _ _ lost => cases lost <;> cases alone
  | pathLimited _ _ _ _ _ _ lost => cases lost <;> cases alone
  | _ => cases alone

/-- No event of a concrete `d` is a RECEIVE the host refuses by itself or a
RELEASE without its CLOSE. -/
macro "call_quiet" : tactic =>
  `(tactic| first
    | (intro _ h; cases h; done)
    | (simp (config := { zetaDelta := true, decide := true })
        [CallsEv.callQuiet, apply_ite CallsEv.callQuiet]; done)
    | (intro x hx; cases x <;> first | rfl | (simp_all [CallsEv.callQuiet]; done)))

/-- A call event with nothing for the program above is no such call. -/
theorem CallsEv.callQuiet_of_above_nil {e : CallsEv Message} (h : CallsEv.above e = []) :
    e.callQuiet = true := by
  unfold CallsEv.callQuiet
  split <;> first | rfl | cases h

/-- An event whose one host event is not a connection's is no such call. -/
theorem CallsEv.callQuiet_of_hostLog_nonConn {e : CallsEv Message} {he : HostEv Message}
    (one : toHostLog [e] = [he]) (hnc : ∀ nm x, he ≠ .conn nm x) : e.callQuiet = true := by
  unfold CallsEv.callQuiet
  split
  · cases one
  · rename_i startsClose
    cases startsClose <;> cases one
    exact (hnc _ _ rfl).elim
  · cases one
    exact (hnc _ _ rfl).elim
  · rfl

/-- The last three rules hold on when the rule on path limits does and what is
added refuses no RECEIVE and releases no connection without its CLOSE. -/
theorem lastRulesOk_append_of_path {l d : List (CallsEv Message)}
    (h : LastRulesOk cfgOf secret tolPpm cfg l cookies settled)
    (path : PathLimitOk cfgOf secret tolPpm cfg (l ++ d) cookies)
    (hr : ∀ x ∈ d, x.callQuiet = true := by call_quiet) :
    LastRulesOk cfgOf secret tolPpm cfg (l ++ d) cookies settled :=
  ⟨path, hostReceiveRefusedOk_append h.2.1 fun x hx => CallsEv.receiveQuiet_of_callQuiet (hr x hx),
    releaseClosesOk_append h.2.2 fun x hx _ _ _ => CallsEv.no_release_of_callQuiet (hr x hx)⟩

theorem lastRulesOk_append_sized {l d : List (CallsEv Message)}
    (h : LastRulesOk cfgOf secret tolPpm cfg l cookies settled)
    (hd : ∀ x ∈ d, ∀ (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)),
      sizeRefusalOk (cfgOf secret) cs pre x)
    (hr : ∀ x ∈ d, x.callQuiet = true := by call_quiet) :
    LastRulesOk cfgOf secret tolPpm cfg (l ++ d) cookies settled :=
  lastRulesOk_append_of_path h (pathLimitOk_append_sized h.1 hd) hr

/-- The last three rules hold on when what is added is no size refusal, refuses
no RECEIVE and releases no connection without its CLOSE. -/
theorem lastRulesOk_append {l d : List (CallsEv Message)}
    (h : LastRulesOk cfgOf secret tolPpm cfg l cookies settled)
    (hd : ∀ x ∈ d, x.sizeQuiet = true)
    (hr : ∀ x ∈ d, x.callQuiet = true := by call_quiet) :
    LastRulesOk cfgOf secret tolPpm cfg (l ++ d) cookies settled :=
  lastRulesOk_append_sized h (sized_of_quiet hd) hr

/-- A log with no size refusal, no refused RECEIVE and no RELEASE without its
CLOSE meets the last three rules. -/
theorem lastRulesOk_of_quiet {d : List (CallsEv Message)}
    (hd : ∀ x ∈ d, x.sizeQuiet = true)
    (hr : ∀ x ∈ d, x.callQuiet = true := by call_quiet) :
    LastRulesOk cfgOf secret tolPpm cfg d cookies settled :=
  lastRulesOk_append (l := [])
    ⟨pathLimitOk_of_quiet (by simp), hostReceiveRefusedOk_nil, releaseClosesOk_nil⟩ hd hr

/-- The last three rules hold on past a refusal the host makes by itself, when
the name of a RECEIVE it refuses was given up. -/
theorem lastRulesOk_snoc_hostRefused {l : List (CallsEv Message)} {t : Nat} {ask : Above}
    {why : CallError} (h : LastRulesOk cfgOf secret tolPpm cfg l cookies settled)
    (given : ∀ nm, ask = .call nm .receive →
      why = .connectionDoesNotExist ∧
        (settled l.length nm ∨ NameGivenUp l nm)) :
    LastRulesOk cfgOf secret tolPpm cfg (l ++ [.hostRefused t ask why]) cookies settled := by
  refine ⟨pathLimitOk_append h.1 (by simp [CallsEv.sizeQuiet]), ?_,
    releaseClosesOk_append h.2.2 (by simp [toHostLog])⟩
  intro i t' nm why' hi
  by_cases lt : i < l.length
  · rw [List.getElem?_append_left lt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
    exact h.2.1 i t' nm why' hi
  · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hi
    split at hi
    · rename_i last
      cases hi
      rw [show i = l.length by omega, List.take_left]
      exact given nm rfl
    · cases hi

/-- The last three rules hold on past a RELEASE without its CLOSE of a
connection on which the application called CLOSE before, under every reading. -/
theorem lastRulesOk_snoc_release {l : List (CallsEv Message)} {t nm : Nat}
    (h : LastRulesOk cfgOf secret tolPpm cfg l cookies settled)
    (closed : ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies →
      ∀ c evs, current (cs nm) (subLog nm (toHostLog l)).length = some (c, evs) →
        (entries evs).any Entry.closeCall = true) :
    LastRulesOk cfgOf secret tolPpm cfg (l ++ [.release t nm false]) cookies settled := by
  refine ⟨pathLimitOk_append h.1 (by simp [CallsEv.sizeQuiet]),
    hostReceiveRefusedOk_append h.2.1 (by simp [CallsEv.receiveQuiet]),
    releaseClosesOk_iff.mpr ((releaseClosesOk_iff.mp h.2.2).snoc ?_)⟩
  intro _ _ _ alone _ cs reads c evs now _
  cases alone
  exact closed cs reads c evs now

theorem lastRulesOk_prefix {l d : List (CallsEv Message)}
    (h : LastRulesOk cfgOf secret tolPpm cfg (l ++ d) cookies settled) :
    LastRulesOk cfgOf secret tolPpm cfg l cookies settled :=
  ⟨pathLimitOk_prefix h.1, hostReceiveRefusedOk_prefix h.2.1,
    releaseClosesOk_iff.mpr (releaseClosesOk_iff.mp h.2.2).of_prefix⟩

/-- `HostReceiveRefusedOk` holds without an event that has no host event,
whatever the event is. -/
theorem hostReceiveRefusedOk_drop_hostless {l m : List (CallsEv Message)} {e : CallsEv Message}
    (hostless : toHostLog [e] = [])
    (h : HostReceiveRefusedOk (l ++ [e] ++ m) settled)
    (steady : ∀ i j nm, settled i nm → settled j nm := by exact fun _ _ _ h => h) :
    HostReceiveRefusedOk (l ++ m) settled := by
  intro i t nm why hi
  by_cases lt : i < l.length
  · have found := h i t nm why (by
      rw [List.append_assoc, List.getElem?_append_left lt]
      rwa [List.getElem?_append_left lt] at hi)
    rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt lt)] at found
    rwa [List.take_append_of_le_length (Nat.le_of_lt lt)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi
    have found := h (l.length + (k + 1)) t nm why (by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hi)
    unfold NameGivenUp NameGiven at found ⊢
    rw [toHostLog_take_insert hostless] at found
    exact ⟨found.1, found.2.imp_left (steady _ _ _)⟩

/-- `HostReceiveRefusedOk` holds across an event with no host event that
refuses no RECEIVE. -/
theorem hostReceiveRefusedOk_insert_hostless {l m : List (CallsEv Message)} {e : CallsEv Message}
    (hostless : toHostLog [e] = []) (quiet : e.receiveQuiet = true)
    (steady : ∀ i j nm, settled i nm → settled j nm := by exact fun _ _ _ h => h) :
    HostReceiveRefusedOk (l ++ [e] ++ m) settled ↔
      HostReceiveRefusedOk (l ++ m) settled := by
  refine ⟨fun h => hostReceiveRefusedOk_drop_hostless hostless h steady, ?_⟩
  intro h i t nm why hi
  rw [List.append_assoc] at hi ⊢
  by_cases lt : i < l.length
  · rw [List.getElem?_append_left lt] at hi
    have found := h i t nm why (by rwa [List.getElem?_append_left lt])
    rw [List.take_append_of_le_length (Nat.le_of_lt lt)] at found ⊢
    exact found
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hi
    cases k with
    | zero =>
      obtain rfl : e = .hostRefused t (.call nm .receive) why := by simpa using hi
      cases quiet
    | succ k =>
      have found := h (l.length + k) t nm why (by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hi)
      have cut : ∀ (r : List (CallsEv Message)) j, (l ++ r).take (l.length + j) = l ++ r.take j :=
        fun r j => by rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      rw [cut] at found ⊢
      refine ⟨found.1, found.2.imp (steady _ _ _) fun given => ?_⟩
      unfold NameGivenUp NameGiven at given ⊢
      rwa [show ([e] ++ m).take (k + 1) = [e] ++ m.take k from rfl, toHostLog_append,
        toHostLog_append, hostless, List.nil_append, ← toHostLog_append]

/-- `ReleaseClosesOk` holds across an event with no host event. -/
theorem releaseClosesOk_insert_hostless {l m : List (CallsEv Message)} {e : CallsEv Message}
    (hostless : toHostLog [e] = []) :
    ReleaseClosesOk cfgOf secret tolPpm cfg (l ++ [e] ++ m) cookies ↔
      ReleaseClosesOk cfgOf secret tolPpm cfg (l ++ m) cookies := by
  rw [releaseClosesOk_iff, releaseClosesOk_iff]
  exact ⟨.drop_hostless hostless, .insert_hostless hostless fun _ _ _ _ alone => by rw [hostless] at alone; cases alone⟩

theorem lastRulesOk_drop_hostless {l m : List (CallsEv Message)} {e : CallsEv Message}
    (hostless : toHostLog [e] = [])
    (h : LastRulesOk cfgOf secret tolPpm cfg (l ++ [e] ++ m) cookies settled)
    (steady : ∀ i j nm, settled i nm → settled j nm := by exact fun _ _ _ h => h) :
    LastRulesOk cfgOf secret tolPpm cfg (l ++ m) cookies settled :=
  ⟨pathLimitOk_drop_hostless hostless h.1,
    hostReceiveRefusedOk_drop_hostless hostless h.2.1 steady,
    (releaseClosesOk_insert_hostless hostless).mp h.2.2⟩

theorem lastRulesOk_insert_hostless {l m : List (CallsEv Message)} {e : CallsEv Message}
    (hostless : toHostLog [e] = []) (quiet : e.receiveQuiet = true := by rfl)
    (sized : e.sizeQuiet = true := by rfl)
    (steady : ∀ i j nm, settled i nm → settled j nm := by exact fun _ _ _ h => h) :
    LastRulesOk cfgOf secret tolPpm cfg (l ++ [e] ++ m) cookies settled ↔
      LastRulesOk cfgOf secret tolPpm cfg (l ++ m) cookies settled :=
  and_congr (pathLimitOk_insert_hostless hostless sized)
    (and_congr (hostReceiveRefusedOk_insert_hostless hostless quiet steady)
      (releaseClosesOk_insert_hostless hostless))

/-! ## From the form with every name settled to a strict one

The host's relation is kept over the form with every name settled. A form that
says which names were settled asks one rule more, `HostReceiveRefusedOk`, and
only a RECEIVE the host refuses by itself can break it. -/

/-- Events that hold no RECEIVE of the program refuse none. -/
theorem receiveQuiet_of_above {d : List (CallsEv Message)}
    (none_ : ∀ nm, Above.call nm .receive ∉ d.flatMap CallsEv.above) :
    ∀ x ∈ d, x.receiveQuiet = true := by
  intro x hx
  cases x with
  | hostRefused t ask why =>
    cases ask with
    | call nm c =>
      cases c <;> first
        | rfl
        | exact absurd (List.mem_flatMap.mpr ⟨_, hx, by simp [CallsEv.above]⟩) (none_ nm)
    | _ => rfl
  | _ => rfl

/-- The strict rule on the log makes the form strict. -/
theorem form_allowed_strict {l : List (CallsEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg cookies fun _ _ => True).Allowed l)
    (strict : HostReceiveRefusedOk l settled) :
    (form Message cfgOf secret tolPpm cfg cookies settled).Allowed l :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, strict, h.2.2.2.2.2.2.2.2⟩

theorem form_recoverable_strict {l : List (CallsEv Message)} {t : Nat}
    (h : (form Message cfgOf secret tolPpm cfg cookies fun _ _ => True).Recoverable l t)
    (strict : HostReceiveRefusedOk l settled) :
    (form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t := by
  obtain ⟨ext, own, later, fin⟩ := h
  exact ⟨ext, own, later, fin.1, fin.2.1, fin.2.2.1, fin.2.2.2.1, fin.2.2.2.2.1, fin.2.2.2.2.2.1,
    fin.2.2.2.2.2.2.1, hostReceiveRefusedOk_append strict fun e he =>
      CallsEv.receiveQuiet_of_callQuiet (CallsEv.callQuiet_of_above_nil (own e he).2),
    fin.2.2.2.2.2.2.2.2⟩

/-- A strict form asks more than the one with every name settled. -/
theorem form_recoverable_weaken {l : List (CallsEv Message)} {t : Nat}
    (h : (form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t) :
    (form Message cfgOf secret tolPpm cfg cookies fun _ _ => True).Recoverable l t := by
  obtain ⟨ext, own, later, fin⟩ := h
  exact ⟨ext, own, later, fin.1, fin.2.1, fin.2.2.1, fin.2.2.2.1, fin.2.2.2.2.1, fin.2.2.2.2.2.1,
    fin.2.2.2.2.2.2.1, fun i t nm why hi => ⟨(fin.2.2.2.2.2.2.2.1 i t nm why hi).1, .inl trivial⟩,
    fin.2.2.2.2.2.2.2.2⟩

end HostCalls
end TcpProtoSpec
