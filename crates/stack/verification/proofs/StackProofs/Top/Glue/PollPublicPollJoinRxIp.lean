import StackProofs.Top.Glue.PollPublicPollJoinSince

/-! # IP from the state where a native step began

IP's calls at a fixed time, with the log and history it had when the step began kept in
front. IP's clock is at most that time before and after each call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue.Poll

section Since

variable {im : IpMemory} {E B U W D : Type}
variable {r : Rfc E B U W D} {rd : PollIpReading B U W D} {bound : Nat}
variable {back : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {backUp : PollIpRefusal → PollIpUp → Prop}
variable {Rel : StackDriven.IpState im → List E → List PollIpEv → Prop}
variable {sized : IpSend U32 fictionet_interface_datagrams.Leading → Nat → Prop} {sizedDown : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {al : Bool} {ev : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}

/-- IP went on from `l₀` and `h₀` by calls at `T`, and its clock is at most `T`. -/
abbrev IpSinceAt (r : Rfc E B U W D) (Rel : StackDriven.IpState im → List E → List PollIpEv → Prop) (l₀ : List E)
    (h₀ : List PollIpEv) (T : U64) (s : StackDriven.IpState im) (h : List PollIpEv) : Prop :=
  LayerTimed Rel r T l₀ h₀ s h ∧ s.host.now.val ≤ callTime T

variable {l₀ : List E} {h₀ : List PollIpEv} {T : U64}

private theorem HeldThen.sinceAt {s : StackDriven.IpState im} {l : List E} {h : List PollIpEv}
    (cap : T.val < U64.max) (clock : s.host.now.val ≤ callTime T) (st : Stamped r l₀ T (l₀ ++ l))
    (held : HeldThen (ipTakes im) r backUp Rel s (l₀ ++ l) (h₀ ++ h) T) :
    HeldOn (ipTakes im) backUp (IpSinceAt r Rel l₀ h₀ T) s h T := by
  have time : callTime T = T.val := callTime_eq_val_of_lt_max cap
  have bound : s.host.now.val ≤ T.val := time ▸ clock
  refine ⟨?_, ?_⟩
  · obtain ⟨s', es, e, r', at', on⟩ := held.drop
    exact ⟨s', e, .grow st r' at' on, time.symm ▸ ip_release_clock_le e bound le_rfl⟩
  · obtain ⟨o, e, ko⟩ := held.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', es, e', r', at', on⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', .grow st r' at' on, time.symm ▸ ip_release_clock_le e' bound le_rfl⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', es', er, r'', at'', on'⟩ := kr why hw
    exact ⟨k', ek, s'', er, .grow st r'' at'' on', time.symm ▸ ip_release_clock_le er bound le_rfl⟩

/-- Every call of IP but the reading of its header, at the time `T`. -/
theorem IpAdmittedClockSpec.lawful_since
    (spec : IpAdmittedClockSpec im r rd bound back backUp Rel sized sizedDown al ev)
    (cap : T.val < U64.max) :
    Lawful (ipTakes im) (ipApi (ipMem im)) bound back backUp (IpSinceAt r Rel l₀ h₀ T)
      sized sizedDown (fun now => now = T) (fun _ _ => False) (evidenceOk ev) (some (fun _ => False)) := by
  have time : callTime T = T.val := callTime_eq_val_of_lt_max cap
  refine ⟨?_, ?_, ?_, fun _ _ impossible => impossible.elim, ?_, ?_, ?_, ?_⟩
  · rintro s h now rfl b okb ⟨⟨l, rel, st⟩, clock⟩
    obtain ⟨a, s', e, hb, k⟩ := withArrivalEvidence_apply okb (spec.arriveAt now b rel clock)
    have clock' : s'.host.now.val ≤ callTime now := time.symm ▸ ip_arrive_clock_le e (time ▸ clock) le_rfl
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨es, r', at', on, hk, -⟩ | ⟨da, -, es, -, r', at', on⟩
    · refine .inl ⟨[], fun hne => ⟨?_, clock'⟩, fun ha => ?_⟩
      · rw [List.map_nil, List.append_nil]; exact .grow st (r' hne) at' on
      · have held := HeldThen.sinceAt cap clock' (h := h ++ [.below b]) (l := l ++ es)
          (by simpa only [List.append_assoc] using st.grow at' on)
          (by simpa only [List.append_assoc] using hk ha)
        subst ha
        simpa [answer] using held
    · exact .inr ⟨da, .grow st r' at' on, clock'⟩
  · rintro s h now rfl ⟨⟨l, rel, st⟩, clock⟩
    obtain ⟨p, s', es, e, r', at', on, -⟩ := spec.pull now rel
    obtain ⟨_, same⟩ := Library.ok_pair_inj ((IpLayerSend.pull_spec (ipMem im) s now).symm.trans e)
    exact ⟨p, s', e, .grow st r' at' on, same ▸ clock⟩
  · rintro s h now rfl q adm ⟨⟨l, rel, st⟩, clock⟩
    obtain ⟨x, s', es, e, r', at', on⟩ := spec.call now q adm rel
    exact ⟨x, s', e, .grow st r' at' on, time.symm ▸ ip_api_call_clock_le e (time ▸ clock) le_rfl⟩
  · rintro s h now rfl rq ⟨⟨l, rel, st⟩, clock⟩
    obtain ⟨s', es, e, r', at', on⟩ := spec.want now rq rel
    exact ⟨s', e, .silent st r' at' on, by rw [ip_want_keeps_now e]; exact clock⟩
  · rintro s h now rfl ⟨⟨l, rel, st⟩, clock⟩
    obtain ⟨o, s', es, e, r', at', k, none_⟩ := spec.prepareAt now rel clock
    have clock' : s'.host.now.val ≤ callTime now := time.symm ▸ ip_prepare_clock_le e (time ▸ clock) le_rfl
    have st' : Stamped r l₀ now (l₀ ++ (l ++ es)) := by
      rw [← List.append_assoc]
      exact st.prepared at' (fun hd is => (k hd is).2.2.1) fun is => (none_ is).1
    refine ⟨o, s', h, e, .refl h, ⟨⟨l ++ es, by simpa only [List.append_assoc] using r', st'⟩, clock'⟩, fun hd ho => ?_⟩
    obtain ⟨bd, sd, -, kemit, ku, kd⟩ := k hd ho
    refine ⟨bd, sd, fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', ee, l', r'', at'', on'⟩ := kemit out hl
      exact ⟨s'', out', ee, l', .grow st' (by simpa only [List.append_assoc] using r'')
        (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on'),
        time.symm ▸ ip_emit_clock_le ee (time ▸ clock') le_rfl⟩
    · obtain ⟨s'', es', eu, r'', at'', on'⟩ := ku f
      exact ⟨s'', eu, .grow st' (by simpa only [List.append_assoc] using r'')
        (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on'),
        by rw [ip_unsent_keeps_now (now := now) (why := f) eu]; exact clock'⟩
    · obtain ⟨s'', es', ed, ⟨r'', -⟩, at'', on'⟩ := kd
      exact ⟨s'', ed, .grow st' (by simpa only [List.append_assoc] using r'')
        (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on'),
        by rw [ip_deferred_keeps_now ed]; exact clock'⟩
  · rintro s h ⟨⟨l, rel, st⟩, clock⟩
    obtain ⟨s', e, r'⟩ := spec.unblocked rel
    exact ⟨s', e, ⟨l, r', st⟩, by rw [ip_unblocked_keeps_now e]; exact clock⟩
  · rintro s h ⟨⟨l, rel, -⟩, -⟩
    obtain ⟨w, e, -⟩ := spec.wake rel
    exact ⟨w, e⟩

/-- What IP does with a refusal from above, at the time `T`. -/
theorem IpAdmittedClockSpec.answers_since
    (spec : IpAdmittedClockSpec im r rd bound back backUp Rel sized sizedDown al ev)
    (cap : T.val < U64.max) :
    Answers (ipTakes im) backUp (IpSinceAt r Rel l₀ h₀ T) (fun now => now = T) (evidenceOk ev) := by
  have time : callTime T = T.val := callTime_eq_val_of_lt_max cap
  refine ⟨?_, ?_⟩
  · rintro s h s' now rfl b x why okb ⟨⟨l, rel, st⟩, clock⟩ ea hb
    obtain ⟨a, s₁, e, -, k⟩ := withArrivalEvidence_apply okb (spec.arriveAt now b rel clock)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ea.symm.trans e)
    have clock' : s'.host.now.val ≤ callTime now := time.symm ▸ ip_arrive_clock_le e (time ▸ clock) le_rfl
    rcases k with ⟨es, -, at', on, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er, r'', at'', on'⟩ := k x rfl why hb
      have st' : Stamped r l₀ now (l₀ ++ (l ++ es)) := by
        simpa only [List.append_assoc] using st.grow at' on
      exact ⟨s'', er, .grow st' (by simpa [answer, List.append_assoc] using r'')
        (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on'),
        time.symm ▸ ip_refused_clock_le er (time ▸ clock') le_rfl⟩
    · cases c
  · rintro s h s' now rfl x why ⟨⟨l, rel, -⟩, clock⟩ ep hb
    obtain ⟨p, s₁, es, e, -, -, -, k⟩ := spec.pull now rel
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ep.symm.trans e)
    obtain ⟨himp, _⟩ := Library.ok_pair_inj ((IpLayerSend.pull_spec (ipMem im) s now).symm.trans e)
    cases himp

/-- The header IP would write. It changes nothing. -/
theorem IpAdmittedClockSpec.header_since
    (spec : IpAdmittedClockSpec im r rd bound back backUp Rel sized sizedDown al ev)
    {s : StackDriven.IpState im} {l : List E} {h : List PollIpEv} (rq : IpSend U32 fictionet_interface_datagrams.Leading) (rel : Rel s l h) :
    ∃ o, (ipTakes im).LayerInst.header s rq = ok (o, s) := by
  obtain ⟨o, prepared, e, r', -⟩ := spec.header_decision rq rel
  exact ⟨o, by rw [e, ip_header_keeps_ip e]⟩

/-- The other things IP's neighbors ask of it, with the history before in front. -/
theorem IpBoundaryWitness.since (w : IpBoundaryWitness im Rel) :
    IpBoundaryWitness im (fun s l h => Rel s (l₀ ++ l) (h₀ ++ h)) where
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

/-- The same for IP at a model. -/
theorem publicIpBoundary {p : PublicProfile} (m : PublicModel p) : IpBoundaryWitness p.ip (PublicIpRel m) where
  deferredFor retry deferred rel := by
    obtain ⟨v, run, next⟩ := ipNativeUnifiedBoundaryWitness.deferredFor retry deferred rel.1
    exact ⟨v, run, next, rel.2⟩
  lowerProgress rel := by
    obtain ⟨v, run, next⟩ := ipNativeUnifiedBoundaryWitness.lowerProgress rel.1
    exact ⟨v, run, next, rel.2⟩
  takeFailedV6 rel := by
    obtain ⟨o, v, run, next⟩ := ipNativeUnifiedBoundaryWitness.takeFailedV6 rel.1
    exact ⟨o, v, run, next, rel.2⟩
  recordFailed t rel := ⟨ipNativeUnifiedBoundaryWitness.recordFailed t rel.1, rel.2⟩
  recordWaiting t rel := ⟨ipNativeUnifiedBoundaryWitness.recordWaiting t rel.1, rel.2⟩

#print axioms IpAdmittedClockSpec.lawful_since
#print axioms IpAdmittedClockSpec.answers_since
#print axioms publicIpBoundary

end StackGlue.Poll
