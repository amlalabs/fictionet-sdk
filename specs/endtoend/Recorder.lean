import EndToEndStatement

namespace EndToEnd
open NetworkSpec

theorem medium_valid : medium.Valid := by
  simp [Config.Valid, medium, Prefix.Valid, Address.Valid, Address.value, Address.width, Limit]

theorem medium_small : medium.Small := by simp [Config.Small, medium]

/-- Containment includes the external host attachment. Even a malicious
packet with a bogus source or a routable-looking embedded address is covered. -/
theorem no_egress {h : History} (execution : ∃ m, Execution NetRefines.translated medium m (networkCalls h))
    (edge : Attachment outside h) : NoEgress h := by
  obtain ⟨m, hm⟩ := execution
  have closed := NetRefines.no_gateway_routes medium m _ medium_valid hm
    (by simp [medium])
  intro t p b member
  obtain ⟨pre, post, eq⟩ := List.append_of_mem member
  obtain ⟨external, e, he, d, _, call⟩ := edge.wiring pre post t p b eq
  apply closed ⟨.next p, .pulled (some d)⟩ _ d p (edge.marked _ external) rfl rfl
  apply List.mem_filterMap.mpr
  refine ⟨e, eq ▸ List.mem_append_left _ he, ?_⟩
  simp [networkEvent, call]

theorem capture_batch (t : Nat) (batch : List Bytes) :
    capture ⟨t, .ingress batch⟩ = batch.flatMap (fun p => capture ⟨t, .ingress [p]⟩) := by
  induction batch with
  | nil => rfl
  | cons _ _ ih => simp [capture] at ih ⊢; exact ih

/-- Reoffering the refused suffix is a new pump call on the previously
captured objects. Neither the retry nor an empty poll creates an attempt. -/
theorem capture_retry (t port : Nat) (sent : List Bytes) (first retry : VisibleStep) :
    ([⟨t, .ingress sent⟩, ⟨t, .network ⟨.step t port sent, .stepped first⟩⟩,
      ⟨t, .network ⟨.step t port first.refused, .stepped retry⟩⟩] : List TimedCall).flatMap capture =
      sent.map (.attempt t) := by simp [capture]

def evaluateCalls (s : NetworkSpec.State) : List Action → List Entry
  | [] => []
  | a :: rest =>
    let (after, o) := evaluate s a
    ⟨s, a, o, after⟩ :: evaluateCalls after rest

private theorem run_calls {c : Config} (run : Run c (initial c) hist s) (actions : List Action) :
    ∃ last, Run c (initial c) (hist ++ evaluateCalls s actions) last := by
  induction actions generalizing hist s with
  | nil => exact ⟨_, by simpa [evaluateCalls] using run⟩
  | cons a rest ih =>
    obtain ⟨result, eq⟩ : ∃ result, evaluate s a = result := ⟨_, rfl⟩
    rcases result with ⟨mid, out⟩
    obtain ⟨last, h⟩ := ih (Run.append (a := a) (o := out) run eq)
    exact ⟨last, by simpa only [evaluateCalls, eq, List.append_assoc, List.singleton_append] using h⟩

private theorem askable_calls (s : NetworkSpec.State) (actions : List Action)
    (fits : ∀ t p bs, .step t p bs ∈ actions → t < Limit ∧ ∀ b ∈ bs, b.length < 2^32) :
    Askable (evaluateCalls s actions) := by
  induction actions generalizing s with
  | nil => intro e member; cases member
  | cons a rest ih =>
    intro e member t p bs call
    rcases List.mem_cons.mp member with rfl | tail
    · exact fits t p bs (List.mem_cons.mpr (.inl call.symm))
    · exact ih _ (fun t p bs h => fits t p bs (List.mem_cons_of_mem _ h)) e tail t p bs call

theorem translated_calls (actions : List Action)
    (fits : ∀ t p bs, .step t p bs ∈ actions → t < Limit ∧ ∀ b ∈ bs, b.length < 2^32) :
    ∃ m, Execution NetRefines.translated medium m
      ((evaluateCalls (initial medium) actions).map Entry.erase) := by
  obtain ⟨s, h⟩ := run_calls (Run.empty (c := medium)) actions
  obtain ⟨m, hm, _⟩ := NetRefines.realizes medium medium_valid medium_small _ s
    (by simpa using h) (askable_calls _ _ fits)
  exact ⟨m, hm⟩

#print axioms no_egress
#print axioms translated_calls
end EndToEnd
