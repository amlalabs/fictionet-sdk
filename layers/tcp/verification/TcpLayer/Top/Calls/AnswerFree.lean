import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Top.Calls.AnswerWindow
import TcpLayer.Top.Calls.OpenWindowSizes

/-! # After the answer to a SYN the first text may go at once

`Answers.text_free`: the answer to our SYN came and opened a window, the application gave SEND text, and none went yet. Then
nothing is in flight, sending is not held off, the window reaches past SND.UNA, and one of the rules of RFC 9293 3.8.6.2.1 lets
text go: all of it, or as much as the largest window the peer ever offered. No timestamps are on the connection, and no segment
that came was an ECN-Echo of RFC 3168 for which this side would slow down (`Answers.unmarked`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.ZeroWindow TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {a : Agreed} {p : List Event} {iss : UInt32} {window : Nat}

/-- Every SYN of the peer on the log is a segment that came. -/
private theorem came_of_peerSyns {syn : Segment} (there : syn ∈ peerSyns p) : ∃ x ∈ rxs p, x.seg = syn := by
  simp only [peerSyns, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id_eq, exists_eq_right] at there
  rcases there with initial | answer
  · obtain ⟨x, first, is⟩ := Option.map_eq_some_iff.mp initial.symm
    exact ⟨x, List.mem_of_find?_eq_some first, is⟩
  · obtain ⟨⟨before, e⟩, inside, is⟩ := List.exists_of_findSome?_eq_some answer.symm
    obtain ⟨_, rfl⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split inside
    cases e with
    | received x =>
      exact ⟨x, List.mem_filterMap.mpr ⟨.received x, by simp, rfl⟩, Option.some.inj (Option.ite_none_right_eq_some.mp is).2⟩
    | _ => cases is

/-- The answer is the one segment that came. -/
private theorem Answers.came (answers : Answers a p iss window) :
    ∃ x, rxs p = [x] ∧ x.seg.header.flags = Flags.ofNat 18 ∧ x.seg.tsValues = [] := by
  obtain ⟨before, x, later, rfl, unheard, quiet, -, -, -, -, flags, -, -, plain⟩ := answers
  refine ⟨x, ?_, flags, plain⟩
  rw [rxs, List.filterMap_append, ← rxs, unheard]
  exact congrArg (x :: ·) quiet

/-- An answer without the Timestamps option leaves the connection without it (RFC 7323 3.2). -/
private theorem Answers.no_stamps {v : IpVersion} {n : Nat} (answers : Answers a p iss window) (ok : AgreedOk v n p a) :
    a.tsOk = false := by
  obtain ⟨selected, -, opened, -⟩ := answers.reads
  obtain ⟨x, came, flags, plain⟩ := answers.came
  have seen : handshakeSeen p = true := by
    refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp opened).1, ?_⟩
    cases is : ourSyns p with
    | nil => cases selected.symm.trans (SendStream.iss_none_of_ourSyns_nil p is)
    | cons => rfl
  have single : crossingSyns p = false := by
    have other : x.seg.isInitialSyn = false := by rw [Segment.isInitialSyn, flags]; rfl
    simp [crossingSyns, came, other]
  have terms := (ok.2 seen).2
  simp only [single, Bool.false_eq_true, ↓reduceIte] at terms
  refine terms.elim And.left fun ⟨_, theirs, _⟩ => ?_
  obtain ⟨syn, inside, stamped⟩ := List.any_eq_true.mp theirs
  obtain ⟨y, there, rfl⟩ := came_of_peerSyns inside
  obtain rfl := List.mem_singleton.mp (came ▸ there)
  simp [plain] at stamped

/-- The answer alone is no ECN-Echo that this side slows down for: no SYN of the peer came before it. -/
theorem Answers.unmarked {before later : List Event} {x : Rx} (answers : Answers a (before ++ .received x :: later) iss window) :
    ecnMayMark before = false := by
  obtain ⟨y, came, -⟩ := answers.came
  have unheard : rxs before = [] := by
    have count := congrArg List.length came
    rw [rxs, List.filterMap_append, List.filterMap_cons_some (by rfl), List.length_append, ← rxs] at count
    exact List.eq_nil_of_length_eq_zero (by simp at count; omega)
  have none_ : peerSyns before = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ there => by
    obtain ⟨_, inside, -⟩ := came_of_peerSyns there
    rw [unheard] at inside; cases inside
  simp [ecnMayMark, none_]

/-- **After the answer alone, text that waits may go.** -/
theorem Answers.text_free {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} (named : nm ∈ names log) {c : Inc Message}
    (member : c ∈ cs nm) (answers : Answers c.agreed c.proto iss window) (room : 0 < window)
    (gave : sendStream (entries c.log) ≠ []) (unsent : sentNew c.agreed (entries c.log) = 0) :
    ∃ net, network c.pair = some net ∧ ¬ sendHeld net c.agreed c.proto ∧
      (sndState c.agreed c.proto).una = (sndState c.agreed c.proto).nxt ∧
      lt32 (sndState c.agreed c.proto).una (iss + 1 + UInt32.ofNat window) = true ∧
      0 < queued c.agreed (entries c.log) ∧ (queued c.agreed (entries c.log) ≤ window ∨
        (sndState c.agreed c.proto).maxWnd ≤ 2 * min (queued c.agreed (entries c.log)) window) ∧ c.agreed.tsOk = false := by
  obtain ⟨selected, una, -, offered, most, -⟩ := answers.reads
  obtain ⟨net, on, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  have text : 0 < written (entries c.log) := List.length_pos_of_ne_nil gave
  have finless : ourFinSeq c.proto = none := Option.eq_none_iff_forall_ne_some.mpr fun _ fin => by
    have := TcpLayerTopCloseArriveCommon.written_le_sentNew_of_endpoint trace fin
    omega
  have small : window < 2 ^ 16 := by
    obtain ⟨_, x, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := answers
    exact x.seg.header.window.toNat_lt
  refine ⟨net, on, ?_, ?_, ?_, by unfold queued; omega, by rw [most]; omega,
    answers.no_stamps (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed trace.valid_trace)⟩
  · rintro (⟨_, shut⟩ | none_)
    · cases offered.symm.trans shut
      exact Nat.lt_irrefl _ room
    · have segment := (open_window_sizes reads named member on offered room).2
      have := none_ (sendMssNow net.version c.agreed c.proto + 20) 20 0
      simp [effSndMss] at this
      omega
  · rcases SendStream.seqState (fun _ _ => True) (entries c.log) trace.1 trace.events_ok
      (fun pe _ => by cases pe.2 <;> simp) with ⟨none_, -⟩ | ⟨_, _, is, state⟩
    · cases selected.symm.trans none_
    · cases selected.symm.trans is
      rw [unsent] at state
      rw [una]
      exact (state.nxt.trans (by rw [show ourFinSeq (proj (entries c.log)) = none from finless]; rfl)).symm
  · rw [una, SendStream.lt32_toNat, UInt32.add_comm (iss + 1), UInt32.add_sub_cancel]
    simp; omega

#print axioms Answers.text_free

end TcpTop
