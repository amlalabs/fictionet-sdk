import StackProofs.Top.Glue.PollPublicPollJoinSince
import StackProofs.Top.Glue.PollPublicPollJoinOwed

/-! # IP from the state where a native step began

IP's calls at a fixed time, with the log and history it had when the step began kept in
front. IP's clock is at most that time before and after each call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue.Poll

section Since

variable {R MB : Usize} {E B U W D : Type}
variable {r : Rfc E B U W D} {rd : PollIpReading B U W D} {bound : Nat}
variable {back : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {backUp : PollIpRefusal → PollIpUp → Prop}
variable {Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
variable {sized : IpSend U32 Unit → Nat → Prop} {sizedDown : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {al : Bool} {ev : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {ready : Option (StackDriven.IpState R MB → Prop)}

theorem LayerSince.grown {S Bl Ab Rq Ur Rd Rf Q A N F : Type}
    {Rel : S → List F → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {s : S} {l₀ l es : List F}
    {h₀ h xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (rel : Rel s (l₀ ++ l ++ es) (h₀ ++ h ++ xs)) :
    LayerSince Rel l₀ h₀ s (h ++ xs) :=
  ⟨l ++ es, by simpa only [List.append_assoc] using rel⟩

theorem LayerSince.silent {S Bl Ab Rq Ur Rd Rf Q A N F : Type}
    {Rel : S → List F → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {s : S} {l₀ l es : List F}
    {h₀ h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (rel : Rel s (l₀ ++ l ++ es) (h₀ ++ h)) :
    LayerSince Rel l₀ h₀ s h :=
  ⟨l ++ es, by simpa only [List.append_assoc] using rel⟩

/-- IP went on from `l₀` and `h₀`, and its clock is at most `T`. -/
abbrev IpSinceAt (Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop) (l₀ : List E)
    (h₀ : List PollIpEv) (T : U64) (s : StackDriven.IpState R MB) (h : List PollIpEv) : Prop :=
  LayerSince Rel l₀ h₀ s h ∧ s.host.now.val ≤ callTime T

variable {l₀ : List E} {h₀ : List PollIpEv} {T : U64}

private theorem HeldThen.sinceAt {s : StackDriven.IpState R MB} {l : List E} {h : List PollIpEv}
    (cap : T.val < U64.max) (clock : s.host.now.val ≤ callTime T)
    (held : HeldThen (ipTakes R MB) r backUp Rel s (l₀ ++ l) (h₀ ++ h) T) :
    HeldOn (ipTakes R MB) backUp (IpSinceAt Rel l₀ h₀ T) s h T := by
  have time : callTime T = T.val := callTime_eq_val_of_lt_max cap
  have bound : s.host.now.val ≤ T.val := time ▸ clock
  refine ⟨?_, ?_⟩
  · obtain ⟨s', es, e, r', -⟩ := held.drop
    exact ⟨s', e, .grown r', time.symm ▸ ip_release_clock_le e bound le_rfl⟩
  · obtain ⟨o, e, ko⟩ := held.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', es, e', r', -⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', .grown r', time.symm ▸ ip_release_clock_le e' bound le_rfl⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', es', er, r'', -⟩ := kr why hw
    exact ⟨k', ek, s'', er, .grown r'', time.symm ▸ ip_release_clock_le er bound le_rfl⟩

/-- Every call of IP but the reading of its header, at the time `T`. -/
theorem IpAdmittedClockSpec.lawful_since
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev ready)
    (cap : T.val < U64.max) :
    Lawful (ipTakes R MB) (ipApi (ipMem R MB)) bound back backUp (IpSinceAt Rel l₀ h₀ T)
      sized sizedDown (fun now => now = T) (fun _ _ => False) (evidenceOk ev) (some (fun _ => False)) := by
  have time : callTime T = T.val := callTime_eq_val_of_lt_max cap
  refine ⟨?_, ?_, ?_, fun _ _ impossible => impossible.elim, ?_, ?_, ?_, ?_⟩
  · rintro s h now rfl b okb ⟨⟨l, rel⟩, clock⟩
    obtain ⟨a, s', e, hb, k⟩ := withArrivalEvidence_apply okb (spec.arriveAt now b rel clock)
    have clock' : s'.host.now.val ≤ callTime now := time.symm ▸ ip_arrive_clock_le e (time ▸ clock) le_rfl
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨es, r', -, -, hk, -⟩ | ⟨da, -, -, es, r', -⟩
    · refine .inl ⟨[], fun hne => ⟨?_, clock'⟩, fun ha => ?_⟩
      · rw [List.map_nil, List.append_nil]; exact .grown (r' hne)
      · have on := HeldThen.sinceAt cap clock' (h := h ++ [.below b]) (l := l ++ es)
          (by simpa only [List.append_assoc] using hk ha)
        subst ha
        simpa [answer] using on
    · exact .inr ⟨da, .grown r', clock'⟩
  · rintro s h now rfl ⟨⟨l, rel⟩, clock⟩
    obtain ⟨p, s', es, e, r', -⟩ := spec.pull now rel
    obtain ⟨_, same⟩ := Library.ok_pair_inj ((IpLayerSend.pull_spec (ipMem R MB) s now).symm.trans e)
    exact ⟨p, s', e, .grown r', same ▸ clock⟩
  · rintro s h now rfl q adm ⟨⟨l, rel⟩, clock⟩
    obtain ⟨x, s', es, e, r', -⟩ := spec.call now q adm rel
    exact ⟨x, s', e, .grown r', time.symm ▸ ip_api_call_clock_le e (time ▸ clock) le_rfl⟩
  · rintro s h now rfl rq ⟨⟨l, rel⟩, clock⟩
    obtain ⟨s', es, e, r', -⟩ := spec.want now rq rel
    exact ⟨s', e, .silent r', by rw [ip_want_keeps_now e]; exact clock⟩
  · rintro s h now rfl ⟨⟨l, rel⟩, clock⟩
    obtain ⟨o, s', es, e, r', -, k, -⟩ := spec.prepareAt now rel clock
    have clock' : s'.host.now.val ≤ callTime now := time.symm ▸ ip_prepare_clock_le e (time ▸ clock) le_rfl
    refine ⟨o, s', h, e, .refl h, ⟨.silent r', clock'⟩, fun hd ho => ?_⟩
    obtain ⟨bd, sd, -, kemit, ku, kd⟩ := k hd ho
    refine ⟨bd, sd, fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', ee, l', r'', -⟩ := kemit out hl
      exact ⟨s'', out', ee, l', .grown (l := l ++ es) (by simpa only [List.append_assoc] using r''),
        time.symm ▸ ip_emit_clock_le ee (time ▸ clock') le_rfl⟩
    · obtain ⟨s'', es', eu, r'', -⟩ := ku f
      exact ⟨s'', eu, .grown (l := l ++ es) (by simpa only [List.append_assoc] using r''),
        by rw [ip_unsent_keeps_now (now := now) (why := f) eu]; exact clock'⟩
    · obtain ⟨s'', es', ed, ⟨r'', -⟩, -⟩ := kd
      exact ⟨s'', ed, .grown (l := l ++ es) (by simpa only [List.append_assoc] using r''),
        by rw [ip_deferred_keeps_now ed]; exact clock'⟩
  · rintro s h ⟨⟨l, rel⟩, clock⟩
    obtain ⟨s', e, r'⟩ := spec.unblocked rel
    exact ⟨s', e, ⟨l, r'⟩, by rw [ip_unblocked_keeps_now e]; exact clock⟩
  · rintro s h ⟨⟨l, rel⟩, -⟩
    obtain ⟨w, e, -⟩ := spec.wake rel
    exact ⟨w, e⟩

/-- What IP does with a refusal from above, at the time `T`. -/
theorem IpAdmittedClockSpec.answers_since
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev ready)
    (cap : T.val < U64.max) :
    Answers (ipTakes R MB) backUp (IpSinceAt Rel l₀ h₀ T) (fun now => now = T) (evidenceOk ev) := by
  have time : callTime T = T.val := callTime_eq_val_of_lt_max cap
  refine ⟨?_, ?_⟩
  · rintro s h s' now rfl b x why okb ⟨⟨l, rel⟩, clock⟩ ea hb
    obtain ⟨a, s₁, e, -, k⟩ := withArrivalEvidence_apply okb (spec.arriveAt now b rel clock)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ea.symm.trans e)
    have clock' : s'.host.now.val ≤ callTime now := time.symm ▸ ip_arrive_clock_le e (time ▸ clock) le_rfl
    rcases k with ⟨es, -, -, -, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er, r'', -⟩ := k x rfl why hb
      exact ⟨s'', er, ⟨l ++ es ++ es', by simpa [answer, List.append_assoc] using r''⟩,
        time.symm ▸ ip_refused_clock_le er (time ▸ clock') le_rfl⟩
    · cases c
  · rintro s h s' now rfl x why ⟨⟨l, rel⟩, clock⟩ ep hb
    obtain ⟨p, s₁, es, e, -, -, -, k⟩ := spec.pull now rel
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ep.symm.trans e)
    obtain ⟨himp, _⟩ := Library.ok_pair_inj ((IpLayerSend.pull_spec (ipMem R MB) s now).symm.trans e)
    cases himp

/-- The header IP would write. It changes nothing. -/
theorem IpAdmittedClockSpec.header_since
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev ready)
    {s : StackDriven.IpState R MB} {h : List PollIpEv} (rq : IpSend U32 Unit) (at_ : IpSinceAt Rel l₀ h₀ T s h) :
    ∃ o, (ipTakes R MB).LayerInst.header s rq = ok (o, s) := by
  obtain ⟨⟨l, rel⟩, clock⟩ := at_
  obtain ⟨o, prepared, e, r', -⟩ := spec.header_decision rq rel
  exact ⟨o, by rw [e, ip_header_keeps_ip e]⟩

/-- A path report told to IP is a call in its history. -/
theorem IpAdmittedClockSpec.told_since
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev ready)
    (cap : T.val < U64.max) {s : StackDriven.IpState R MB} {h : List PollIpEv}
    (report : fictionet_interface_datagrams.TooBig) (at_ : IpSinceAt Rel l₀ h₀ T s h) :
    ∃ s' q a, (ipTold (ipMem R MB)).told s T report = ok s' ∧
      IpSinceAt Rel l₀ h₀ T s' (h ++ [.above (.call q), .up (.answer a)]) ∧
      StackIpTold.ipLessonCall q = true ∧ StackIpTold.ipLessonAnswer a = true := by
  obtain ⟨x, s', called, kept⟩ := (spec.lawful_since cap).call T rfl (.pathTooBig report) trivial at_
  change (do let written ← fictionet_layer_ip.Ip.path_too_big (ipMem R MB) s T report; ok (.taken, written)) =
    ok (x, s') at called
  obtain ⟨w, told, same⟩ := Library.bind_ok_inv called
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
  exact ⟨w, _, _, told, kept, rfl, rfl⟩

/-- The other things IP's neighbors ask of it, with the history before in front. -/
theorem IpBoundaryWitness.since (w : IpBoundaryWitness R MB Rel) :
    IpBoundaryWitness R MB (fun s l h => Rel s (l₀ ++ l) (h₀ ++ h)) where
  deferredFor retry deferred rel := w.deferredFor retry deferred rel
  lowerProgress rel := w.lowerProgress rel
  takeFailedV6 rel := by
    obtain ⟨o, u', e, r'⟩ := w.takeFailedV6 rel
    exact ⟨o, u', e, by simpa only [List.append_assoc] using r'⟩
  recordFailed t rel := by simpa only [List.append_assoc] using w.recordFailed t rel
  recordWaiting t rel := by
    rw [← List.append_assoc] at rel ⊢
    exact w.recordWaiting t rel

end Since

/-- The same for IP at a model. None of these calls writes the host, so the owed messages stay. -/
theorem publicIpBoundary {p : PublicProfile} (m : PublicModel p) : IpBoundaryWitness p.R p.MB (PublicIpRel m) where
  deferredFor retry deferred rel := by
    obtain ⟨v, e, r'⟩ := ipNativeUnifiedBoundaryWitness.deferredFor retry deferred rel.1
    exact ⟨v, e, r', rel.2.sameHost (.deferredFor ((ip_deferred_for_after_deferred deferred retry).trans e))
      (ip_deferred_for_host deferred e)⟩
  lowerProgress {u l h} rel := by
    obtain ⟨v, e, r'⟩ := ipNativeUnifiedBoundaryWitness.lowerProgress rel.1
    refine ⟨v, e, r', rel.2.sameHost (.lowerProgress (now := 0#u64) e) ?_⟩
    rcases IpEffect.ip_lower_progress_effect (ipMem p.R p.MB) u with same | clear
    · rw [← Library.ok_inj (same.symm.trans e)]
    · rw [← Library.ok_inj (clear.symm.trans e)]
  takeFailedV6 {u l h} rel := by
    obtain ⟨o, u', e, r'⟩ := ipNativeUnifiedBoundaryWitness.takeFailedV6 rel.1
    refine ⟨o, u', e, r', rel.2.sameHost (.takeFailed6 (now := 0#u64) e) ?_⟩
    rw [← (Library.ok_pair_inj ((IpEffect.ip_take_failed_v6_effect (ipMem p.R p.MB) u).symm.trans e)).2]
  recordFailed t rel := ⟨ipNativeUnifiedBoundaryWitness.recordFailed t rel.1, rel.2⟩
  recordWaiting t rel := ⟨ipNativeUnifiedBoundaryWitness.recordWaiting t rel.1, rel.2⟩

#print axioms IpAdmittedClockSpec.lawful_since
#print axioms IpAdmittedClockSpec.answers_since
#print axioms IpAdmittedClockSpec.told_since
#print axioms publicIpBoundary

end StackGlue.Poll
