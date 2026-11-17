import DnsState
import DnsDecodedNames

namespace DnsEngine.Interface

def AskedQuestionsValid (s : State) : Prop :=
  ∀ a ∈ s.asked, ∀ q ∈ a.query.question, q.qname.Valid

theorem AskedQuestionsValid.held {s t : State} (h : SameHeld s t) (hs : AskedQuestionsValid s) :
    AskedQuestionsValid t := by
  intro a ha
  exact hs a (h.1 ▸ ha)

theorem receive_askedQuestionsValid {cfg : Config} {r : Route} {m : Dns.Message} {size : Nat}
    {s t : State} (h : Receive cfg r m size s t) (hm : MessageBelow m size)
    (hs : AskedQuestionsValid s) : AskedQuestionsValid t := by
  cases h with
  | question =>
    intro a ha
    simp only [keepQuestion, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hs a ha
    · exact messageBelow_questions_valid hm
  | finish p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_finish _ p _))
  | canonical p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_of rfl rfl rfl))
  | truncated p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_of rfl rfl rfl))
  | ednsFallback p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_of rfl rfl rfl))
  | ednsFail p => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_finish _ p _))
  | serverFault p e imm => exact hs.held ((sameHeld_recordRtt s p r).trans (sameHeld_removeServer _ p e imm))
  | _ => exact hs

theorem transition_askedQuestionsValid {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hi : InputBelow cfg s i)
    (hs : AskedQuestionsValid s) : AskedQuestionsValid t := by
  cases h with
  | receive _ r _ _ _ hr =>
    apply receive_askedQuestionsValid hr _ (hs.held (sameHeld_touch s r))
    cases r with
    | udp => exact hi.2.2
    | tcp => exact hi.2
  | malformed r => exact hs.held ((sameHeld_touch s r).trans (sameHeld_of rfl rfl rfl))
  | closed => exact fun a ha => hs a (List.mem_filter.mp ha).1
  | abortConnection =>
    split
    · exact fun a ha => hs a (List.mem_filter.mp ha).1
    · exact hs
  | answer =>
    intro a ha
    rw [touch_asked] at ha
    exact hs a (List.mem_filter.mp ha).1
  | tick _ _ _ _ ha =>
    intro a ham
    rw [closeIdle_noAsked (answerAll_done ha)] at ham
    cases ham
  | _ => exact hs

theorem Obligations.asked_questions_valid {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) : AskedQuestionsValid (impl.view st) := by
  induction hr with
  | start => rw [(h.start cfg hc).2]; exact fun _ ha => by cases ha
  | step st i hr hi ih => exact transition_askedQuestionsValid (h.refines cfg hc st i hr hi) hi ih

#print axioms AskedQuestionsValid.held
#print axioms receive_askedQuestionsValid
#print axioms transition_askedQuestionsValid
#print axioms Obligations.asked_questions_valid

end DnsEngine.Interface
