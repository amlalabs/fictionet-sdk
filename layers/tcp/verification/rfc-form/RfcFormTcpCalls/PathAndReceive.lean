import RfcFormTcpCalls.Bridge

/-! # The last two rules of the call form, kept together

`form` ends with the rule on path limits (`PathLimitOk`) and the rule on a
RECEIVE the host refuses by itself (`HostReceiveRefusedOk`). Both read the log
only before the event they judge, so every step of the host keeps them the
same way: `pathAndReceiveOk_append` asks only that what is added is no size
refusal and refuses no RECEIVE. -/

open Machines

namespace TcpProtoSpec
namespace HostCalls

open HostForm

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
  {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
  {settled : Nat → Nat → Prop}

/-- The last two rules of `form`, with every name settled unless `settled` says
which. -/
abbrev PathAndReceiveOk (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : EndpointConfig) (log : List (CallsEv Message)) (cookies : Option Cookie.Tag)
    (settled : Nat → Nat → Prop := fun _ _ => True) : Prop :=
  PathLimitOk cfgOf secret tolPpm cfg log cookies ∧
    HostReceiveRefusedOk log settled

/-- No event of a concrete `d` is a RECEIVE the host refuses by itself. -/
macro "receive_quiet" : tactic =>
  `(tactic| first
    | (intro _ h; cases h; done)
    | (simp (config := { zetaDelta := true, decide := true })
        [CallsEv.receiveQuiet, apply_ite CallsEv.receiveQuiet]; done)
    | (intro x hx; cases x <;> first | rfl | (simp_all [CallsEv.receiveQuiet]; done)))

/-- A call event with nothing for the program above is no RECEIVE the host
refuses by itself. -/
theorem CallsEv.receiveQuiet_of_above_nil {e : CallsEv Message} (h : CallsEv.above e = []) :
    e.receiveQuiet = true := by
  cases e <;> first | rfl | simp [CallsEv.above] at h

theorem pathAndReceiveOk_append_sized {l d : List (CallsEv Message)}
    (h : PathAndReceiveOk cfgOf secret tolPpm cfg l cookies settled)
    (hd : ∀ x ∈ d, ∀ (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)),
      sizeRefusalOk (cfgOf secret) cs pre x)
    (hr : ∀ x ∈ d, x.receiveQuiet = true := by receive_quiet) :
    PathAndReceiveOk cfgOf secret tolPpm cfg (l ++ d) cookies settled :=
  ⟨pathLimitOk_append_sized h.1 hd, hostReceiveRefusedOk_append h.2 hr⟩

/-- The last two rules hold on when what is added is no size refusal and
refuses no RECEIVE. -/
theorem pathAndReceiveOk_append {l d : List (CallsEv Message)}
    (h : PathAndReceiveOk cfgOf secret tolPpm cfg l cookies settled)
    (hd : ∀ x ∈ d, x.sizeQuiet = true)
    (hr : ∀ x ∈ d, x.receiveQuiet = true := by receive_quiet) :
    PathAndReceiveOk cfgOf secret tolPpm cfg (l ++ d) cookies settled :=
  ⟨pathLimitOk_append h.1 hd, hostReceiveRefusedOk_append h.2 hr⟩

/-- A log with no size refusal and no refused RECEIVE meets the last two
rules. -/
theorem pathAndReceiveOk_of_quiet {d : List (CallsEv Message)}
    (hd : ∀ x ∈ d, x.sizeQuiet = true)
    (hr : ∀ x ∈ d, x.receiveQuiet = true := by receive_quiet) :
    PathAndReceiveOk cfgOf secret tolPpm cfg d cookies settled :=
  ⟨pathLimitOk_of_quiet hd, hostReceiveRefusedOk_append (l := []) hostReceiveRefusedOk_nil hr⟩

/-- The last two rules hold on past a refusal the host makes by itself, when
the name of a RECEIVE it refuses was given up. -/
theorem pathAndReceiveOk_snoc_hostRefused {l : List (CallsEv Message)} {t : Nat} {ask : Above}
    {why : CallError} (h : PathAndReceiveOk cfgOf secret tolPpm cfg l cookies settled)
    (given : ∀ nm, ask = .call nm .receive →
      why = .connectionDoesNotExist ∧
        (settled l.length nm ∨ NameGivenUp l nm)) :
    PathAndReceiveOk cfgOf secret tolPpm cfg (l ++ [.hostRefused t ask why]) cookies settled := by
  refine ⟨pathLimitOk_append h.1 (by simp [CallsEv.sizeQuiet]), ?_⟩
  intro i t' nm why' hi
  by_cases lt : i < l.length
  · rw [List.getElem?_append_left lt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
    exact h.2 i t' nm why' hi
  · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hi
    split at hi
    · rename_i last
      cases hi
      rw [show i = l.length by omega, List.take_left]
      exact given nm rfl
    · cases hi

theorem pathAndReceiveOk_prefix {l d : List (CallsEv Message)}
    (h : PathAndReceiveOk cfgOf secret tolPpm cfg (l ++ d) cookies settled) :
    PathAndReceiveOk cfgOf secret tolPpm cfg l cookies settled :=
  ⟨pathLimitOk_prefix h.1, hostReceiveRefusedOk_prefix h.2⟩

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
    have same : toHostLog ((l ++ [e] ++ m).take (l.length + (k + 1))) =
        toHostLog ((l ++ m).take (l.length + k)) := by
      have cut : ∀ (r : List (CallsEv Message)) j, (l ++ r).take (l.length + j) = l ++ r.take j :=
        fun r j => by rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      rw [List.append_assoc, cut, cut, show ([e] ++ m).take (k + 1) = [e] ++ m.take k from rfl,
        toHostLog_append, toHostLog_append, toHostLog_append, hostless, List.nil_append]
    unfold NameGivenUp NameGiven at found ⊢
    rw [same] at found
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

theorem pathAndReceiveOk_drop_hostless {l m : List (CallsEv Message)} {e : CallsEv Message}
    (hostless : toHostLog [e] = [])
    (h : PathAndReceiveOk cfgOf secret tolPpm cfg (l ++ [e] ++ m) cookies settled)
    (steady : ∀ i j nm, settled i nm → settled j nm := by exact fun _ _ _ h => h) :
    PathAndReceiveOk cfgOf secret tolPpm cfg (l ++ m) cookies settled :=
  ⟨(pathLimitOk_insert_hostless hostless).mp h.1,
    hostReceiveRefusedOk_drop_hostless hostless h.2 steady⟩

theorem pathAndReceiveOk_insert_hostless {l m : List (CallsEv Message)} {e : CallsEv Message}
    (hostless : toHostLog [e] = []) (quiet : e.receiveQuiet = true := by rfl)
    (steady : ∀ i j nm, settled i nm → settled j nm := by exact fun _ _ _ h => h) :
    PathAndReceiveOk cfgOf secret tolPpm cfg (l ++ [e] ++ m) cookies settled ↔
      PathAndReceiveOk cfgOf secret tolPpm cfg (l ++ m) cookies settled :=
  and_congr (pathLimitOk_insert_hostless hostless)
    (hostReceiveRefusedOk_insert_hostless hostless quiet steady)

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
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, strict⟩

theorem form_recoverable_strict {l : List (CallsEv Message)} {t : Nat}
    (h : (form Message cfgOf secret tolPpm cfg cookies fun _ _ => True).Recoverable l t)
    (strict : HostReceiveRefusedOk l settled) :
    (form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t := by
  obtain ⟨ext, own, later, fin⟩ := h
  exact ⟨ext, own, later, fin.1, fin.2.1, fin.2.2.1, fin.2.2.2.1, fin.2.2.2.2.1, fin.2.2.2.2.2.1,
    fin.2.2.2.2.2.2.1, hostReceiveRefusedOk_append strict fun e he =>
      CallsEv.receiveQuiet_of_above_nil (own e he).2⟩

/-- A strict form asks more than the one with every name settled. -/
theorem form_recoverable_weaken {l : List (CallsEv Message)} {t : Nat}
    (h : (form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t) :
    (form Message cfgOf secret tolPpm cfg cookies fun _ _ => True).Recoverable l t := by
  obtain ⟨ext, own, later, fin⟩ := h
  exact ⟨ext, own, later, fin.1, fin.2.1, fin.2.2.1, fin.2.2.2.1, fin.2.2.2.2.1, fin.2.2.2.2.2.1,
    fin.2.2.2.2.2.2.1, fun i t nm why hi => ⟨(fin.2.2.2.2.2.2.2 i t nm why hi).1, .inl trivial⟩⟩

end HostCalls
end TcpProtoSpec
