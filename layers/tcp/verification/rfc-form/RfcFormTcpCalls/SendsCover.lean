import RfcFormTcpCalls.RefusalKept
import RfcFormTcpUniqAcks
import TcpProtoSpec.Replies.Part1
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.Core.PawsVerdict

/-! # A segment sent answers every ACK owed when it goes

`SendsCover`: the acknowledgment number of every segment sent, a reset apart, is at least the
RCV.NXT of every ACK owed at that point. With it, and the rules every log meets, every segment PAWS
refused was answered or its ACK is still owed (`refusalKept_of_covers`). -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

open TcpProtoSpec

variable {net : Network} {cfg : LocalConfig} {a : Agreed}

/-- RFC 9293 3.10.7.4 (MUST-58): one ACK answers all that are owed when it goes. -/
def SendsCover (a : Agreed) (tr : List Event) : Prop :=
  ∀ (j : Nat) (t : Tx), tr[j]? = some (.sent t) → t.seg.header.flags.rst = false →
    ∀ n, Reply.ack n ∈ owedReplies a (tr.take j) → le32 n t.seg.header.ack = true

/-- `e` is a segment sent that is no reset. -/
def plainSend : Event → Bool
  | .sent t => !t.seg.header.flags.rst
  | _ => false

/-- No segment goes but resets. -/
def OnlyResets (es : List Event) : Prop :=
  ∀ t, Event.sent t ∈ es → t.seg.header.flags.rst = true

theorem OnlyResets.of_any {es : List Event} (quiet : es.any plainSend = false) : OnlyResets es := by
  intro t member
  have := List.any_eq_false.mp quiet _ member
  simpa [plainSend] using this

theorem SendsCover.nil : SendsCover a [] := fun j t at_ => by simp at at_

theorem SendsCover.prefix {p q : List Event} (covers : SendsCover a (p ++ q)) : SendsCover a p := by
  intro j t at_ plain n owed
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  exact covers j t (by rw [List.getElem?_append_left inside]; exact at_) plain n
    (by rw [List.take_append_of_le_length (Nat.le_of_lt inside)]; exact owed)

/-- What the segments after `p` must do for the longer log. -/
theorem SendsCover.append {p es : List Event} (covers : SendsCover a p)
    (after : ∀ (k : Nat) (t : Tx), es[k]? = some (.sent t) → t.seg.header.flags.rst = false →
      ∀ n, Reply.ack n ∈ owedReplies a (p ++ es.take k) → le32 n t.seg.header.ack = true) :
    SendsCover a (p ++ es) := by
  intro j t at_ plain n owed
  rcases Nat.lt_or_ge j p.length with inside | outside
  · rw [List.getElem?_append_left inside] at at_
    rw [List.take_append_of_le_length (Nat.le_of_lt inside)] at owed
    exact covers j t at_ plain n owed
  · rw [List.getElem?_append_right outside] at at_
    refine after (j - p.length) t at_ plain n ?_
    rw [List.take_append, List.take_of_length_le outside] at owed
    exact owed

/-- The frame of a step that sends nothing but resets. -/
theorem SendsCover.append_resets {p es : List Event} (covers : SendsCover a p)
    (resets : OnlyResets es) : SendsCover a (p ++ es) :=
  covers.append fun _ t at_ plain => by
    rw [resets t (List.mem_of_getElem? at_)] at plain
    cases plain

/-- The log grows by events that send nothing but resets. -/
theorem SendsCover.append_quiet {p es : List Event} (covers : SendsCover a p)
    (quiet : es.any plainSend = false := by rfl) : SendsCover a (p ++ es) :=
  covers.append_resets (.of_any quiet)

/-- A peer's <SYN> taken in LISTEN is owed a <SYN,ACK> and no ACK: what goes next covers it. -/
theorem SendsCover.of_opening {r y : Rx} {t : Tx} (taken : r.d.action = .process) :
    SendsCover a [.received r, .sent t, .received y] := by
  have first : SendsCover a ([.received r] ++ [.sent t]) := by
    refine (SendsCover.nil.append_quiet (es := [.received r])).append fun k u at_ _ n owed => ?_
    have zero : k = 0 := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simpa using this
    subst zero
    have owed : Reply.ack n ∈ TcpProtoSpec.owedStep a [] ([], .received r) := owed
    rcases TcpProtoSpec.Replies.owedStep_received_mem owed with old | demanded
    · rw [settleOwed_of_peerSyn_none _ _ rfl] at old
      cases old
    · have start : phase a [] = .start := rfl
      simp [demandedReply, taken, start] at demanded
  exact first.append_quiet (es := [.received y])

/-- The replies are the same, so what covers them is too. -/
theorem SendsCover.congr {a' : Agreed} {p : List Event} (covers : SendsCover a p)
    (same : ∀ j, owedReplies a' (p.take j) = owedReplies a (p.take j)) : SendsCover a' p :=
  fun j t at_ plain n owed => covers j t at_ plain n (same j ▸ owed)

private theorem ack_of_owedStep_not_received {e : Event} {p : List Event} {o : List Reply} {n : UInt32}
    (none_ : e.rx? = none) (owed : Reply.ack n ∈ TcpProtoSpec.owedStep a o (p, e)) : Reply.ack n ∈ o := by
  cases e with
  | received x => cases none_
  | sent t => exact (TcpProtoSpec.Replies.owedStep_sent_sublist (a := a) (pre := p) (tx := t) _).subset owed
  | closed _ _ => cases owed
  | _ => exact owed

private theorem next_after_not_received {e : Event} (p : List Event) (none_ : e.rx? = none) :
    (receiveState a (p ++ [e])).map (·.next) = (receiveState a p).map (·.next) := by
  simp only [receiveState, Progress.withPrefix_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  unfold receiveStep
  cases e with
  | received x => cases none_
  | sent t => simp only [Option.map_map]; rfl
  | _ => rfl

private theorem run_without_arrivals (p : List Event) :
    ∀ es : List Event, (∀ e ∈ es, e.rx? = none) →
      (∀ n, Reply.ack n ∈ owedReplies a (p ++ es) → Reply.ack n ∈ owedReplies a p) ∧
      (receiveState a (p ++ es)).map (·.next) = (receiveState a p).map (·.next) := by
  intro es
  induction es using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton es e ih =>
    intro none_
    obtain ⟨owed, next⟩ := ih fun x member => none_ x (List.mem_append_left _ member)
    have last := none_ e (by simp)
    rw [← List.append_assoc]
    refine ⟨fun n member => owed n ?_, (next_after_not_received _ last).trans next⟩
    rw [ResetProgress.owedReplies_append] at member
    exact ack_of_owedStep_not_received last member

theorem phase_after_peerSyn {p : List Event} (seen : (peerSyn p).isSome = true) :
    phase a p ≠ .start ∧ phase a p ≠ .synSent := by
  unfold phase
  simp only [seen]
  constructor <;> repeat' split
  all_goals simp_all

/-- A segment that is no reset acknowledges RCV.NXT once the peer's <SYN> was processed. -/
theorem sent_ack_next {p : List Event} {t : Tx} (rules : SendRules net cfg a p t)
    (seen : (peerSyn p).isSome = true) (plain : t.seg.header.flags.rst = false) :
    t.seg.header.flags.ack = true ∧ RcvNxtOk a p t.seg.header.ack := by
  obtain ⟨-, -, -, -, initial, both, other, -⟩ := rules
  cases syn : t.seg.header.flags.syn with
  | false => exact ⟨(other syn plain).2.1, (other syn plain).2.2.2.2⟩
  | true =>
    cases ack : t.seg.header.flags.ack with
    | true => exact ⟨rfl, (both syn ack).2.2⟩
    | false =>
      have phases := phase_after_peerSyn (a := a) seen
      exact ((initial syn ack).elim phases.1 phases.2).elim

/-- The frame of a step in which no segment arrives: what goes acknowledges RCV.NXT, and the ACKs
owed before the step are at most that. -/
theorem SendsCover.append_sends {p es : List Event} (covers : SendsCover a p)
    (events : ∀ pe ∈ withPrefix (p ++ es), EventOk net cfg a pe)
    (below : ∀ n, Reply.ack n ∈ owedReplies a p → (peerSyn p).isSome = true ∧
      ∃ q, receiveState a p = some q ∧ le32 n q.next = true)
    (no_arrival : ∀ e ∈ es, e.rx? = none) : SendsCover a (p ++ es) := by
  refine covers.append fun k t at_ plain n owed => ?_
  have run := run_without_arrivals (a := a) p (es.take k)
    fun e member => no_arrival e (List.mem_of_mem_take member)
  obtain ⟨seen, q, state, le⟩ := below n (run.1 n owed)
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have found : (p ++ es)[p.length + k]? = some (.sent t) := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact at_
  have ok := events _ (Uniq.mem_withPrefix_of_getElem? _ found)
  rw [List.take_length_add_append] at ok
  have next := (sent_ack_next ok.sent_rules (Uniq.peerSyn_isSome_mono p _ seen) plain).2
  have same := run.2
  rw [state] at same
  unfold RcvNxtOk at next
  cases now : receiveState a (p ++ es.take k) with
  | none => rw [now] at same; cases same
  | some r =>
    rw [now] at next same
    have eq : r.next = q.next := Option.some.inj same
    rw [show t.seg.header.ack = r.next from next, eq]
    exact le

/-! ## The segments PAWS refused -/

private theorem ack_mem_settleOwed {p : List Event} {x : Rx} {o : List Reply} {n : UInt32}
    (member : Reply.ack n ∈ o) : Reply.ack n ∈ settleOwed a p x o := by
  unfold settleOwed
  split
  · split
    · exact List.mem_filter.mpr ⟨member, rfl⟩
    · exact List.mem_map.mpr ⟨_, member, rfl⟩
  · exact member

private theorem ack_mem_removeAnsweredRst {s : Segment} {n : UInt32} :
    ∀ {o o' : List Reply}, removeAnsweredRst s o = some o' → Reply.ack n ∈ o → Reply.ack n ∈ o'
  | [], _, some_, _ => by cases some_
  | r :: rest, o', some_, member => by
    cases r with
    | rst orig =>
      have later : Reply.ack n ∈ rest := by simpa using member
      unfold removeAnsweredRst at some_
      split at some_
      · cases some_; exact later
      · obtain ⟨kept, found, rfl⟩ := Option.map_eq_some_iff.mp some_
        exact List.mem_cons_of_mem _ (ack_mem_removeAnsweredRst found later)
    | _ =>
      obtain ⟨kept, found, rfl⟩ := Option.map_eq_some_iff.mp some_
      rcases List.mem_cons.mp member with same | later
      · rw [same]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ack_mem_removeAnsweredRst found later)

private theorem no_rst_of_removeAnsweredRst_none {s : Segment} :
    ∀ {o : List Reply}, removeAnsweredRst s o = none → ∀ orig, Reply.rst orig ∈ o → ¬ RstFormOk orig s
  | [], _, _, member => by cases member
  | r :: rest, none_, orig, member => by
    cases r with
    | rst first =>
      unfold removeAnsweredRst at none_
      split at none_
      · cases none_
      · next other =>
        rcases List.mem_cons.mp member with same | later
        · cases same; exact other
        · exact no_rst_of_removeAnsweredRst_none (Option.map_eq_none_iff.mp none_) orig later
    | _ =>
      rcases List.mem_cons.mp member with same | later
      · cases same
      · exact no_rst_of_removeAnsweredRst_none (Option.map_eq_none_iff.mp none_) orig later

private theorem AckedOrEnded.append {p es : List Event} {i : Nat} {x : Rx} (answered : AckedOrEnded p i x) :
    AckedOrEnded (p ++ es) i x := by
  rcases answered with ⟨k, t, past, found, rest⟩ | ⟨k, past, few, over⟩
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    exact .inl ⟨k, t, past, by rw [List.getElem?_append_left inside]; exact found, rest⟩
  · exact .inr ⟨k, past, by rw [List.length_append]; omega,
      by rw [List.take_append_of_le_length (by omega)]; exact over⟩

/-- An ACK owed stays owed until a segment answers it, in a log that has not ended and is not about
to end by a reset. -/
private theorem owed_or_answered {p : List Event} {e : Event} {i : Nat} {x : Rx}
    (ok : EventOk net cfg a (p, e)) (covers : SendsCover a (p ++ [e]))
    (live : ended (p ++ [e]) = false) (no_close : awaitingRstClose (p ++ [e]) = false)
    (no_abort : pendingAbort a (p ++ [e]) = false) (seen : (peerSyn p).isSome = true)
    (before : i < p.length) (owed : Reply.ack x.d.rcvNxt ∈ owedReplies a p) :
    AckedOrEnded (p ++ [e]) i x ∨ Reply.ack x.d.rcvNxt ∈ owedReplies a (p ++ [e]) := by
  rw [ResetProgress.ended_append, Bool.or_eq_false_iff] at live
  cases e with
  | received y =>
    refine .inr ?_
    have over : (y.d.action == .reset || y.d.action == .toListen || y.d.action == .reopen) = false :=
      live.2
    have open_ : (y.d.action == .rstClose) = false := by
      unfold awaitingRstClose at no_close
      rw [ResetProgress.lastRxTx_append] at no_close
      exact no_close
    rw [ResetProgress.owedReplies_append]
    unfold TcpProtoSpec.owedStep
    simp only [over, open_, Bool.false_eq_true, ↓reduceIte]
    split
    · exact mem_queueDemand.mpr (.inl (ack_mem_settleOwed owed))
    · exact ack_mem_settleOwed owed
  | sent t =>
    cases reset : t.seg.header.flags.rst with
    | false =>
      have at_ : (p ++ [Event.sent t])[p.length]? = some (.sent t) := by simp
      refine .inl (.inl ⟨p.length, t, before, at_, (sent_ack_next ok.sent_rules seen reset).1, reset, ?_⟩)
      exact covers p.length t at_ reset _ (by rw [List.take_left]; exact owed)
    | true =>
      refine .inr ?_
      rw [ResetProgress.owedReplies_append]
      unfold TcpProtoSpec.owedStep
      simp only [reset, ↓reduceIte]
      cases answers : removeAnsweredRst t.seg (owedReplies a p) with
      | some o => exact ack_mem_removeAnsweredRst answers owed
      | none =>
        exfalso
        have quiet : ((owedReplies a p).any fun q => match q with
            | .rst o => decide (RstFormOk o t.seg)
            | _ => false) = false := by
          refine List.any_eq_false.mpr fun q member => ?_
          cases q with
          | rst orig => simpa using no_rst_of_removeAnsweredRst_none answers orig member
          | _ => simp
        unfold pendingAbort at no_abort
        rw [List.getLast?_concat, List.dropLast_concat] at no_abort
        simp only [reset, Bool.true_and] at no_abort
        exact Bool.noConfusion ((congrArg (!·) quiet).symm.trans no_abort)
  | closed _ _ => exact absurd live.2 (by simp)
  | _ => exact .inr (by rw [ResetProgress.owedReplies_append]; exact owed)

/-- Every segment PAWS refused and TCP answers got its answer, or it is owed: the connection's log
has ended, or no reset is about to end it. -/
theorem refusalKept_of_covers :
    ∀ {tr : List Event}, (∀ pe ∈ withPrefix tr, EventOk net cfg a pe) → SendsCover a tr →
      (ended tr = true ∨ (awaitingRstClose tr = false ∧ pendingAbort a tr = false)) →
      RefusalKept a tr := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _ _ _ i x found; simp at found
  | append_singleton p e ih =>
    intro events covers quiet i x found refused replies
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [List.length_append, List.length_singleton] at bound
    cases over : ended (p ++ [e]) with
    | true =>
      exact .inl (.inr ⟨p.length, by omega, by simp, by
        rw [List.take_of_length_le (by simp)]; exact over⟩)
    | false =>
      obtain ⟨no_close, no_abort⟩ := quiet.resolve_left (by rw [over]; simp)
      rw [Progress.withPrefix_append] at events
      have ok : EventOk net cfg a (p, e) := events _ (by simp)
      have live := over
      rw [ResetProgress.ended_append, Bool.or_eq_false_iff] at live
      have quiet_before : awaitingRstClose p = false ∧ pendingAbort a p = false := by
        constructor
        · cases waits : awaitingRstClose p with
          | false => rfl
          | true =>
            obtain ⟨t, sent⟩ := ok.2.2.1 waits
            change e = .sent t at sent
            subst sent
            exact (waits.symm.trans live.2)
        · cases waits : pendingAbort a p with
          | false => rfl
          | true =>
            obtain ⟨t, closes⟩ := ok.2.2.2.1 waits
            change e = .closed t .abort at closes
            subst closes
            exact absurd live.2 (by simp)
      have kept := ih (fun pe member => events pe (List.mem_append_left _ member)) covers.prefix
        (.inr quiet_before)
      rcases Nat.lt_or_ge i p.length with inside | outside
      · rw [List.getElem?_append_left inside] at found
        rcases kept i x found refused replies with answered | owed
        · exact .inl answered.append
        · have recv := (events _ (List.mem_append_left _
            (Uniq.mem_withPrefix_of_getElem? _ found))).recv_ok
          obtain ⟨_, _, seen, _⟩ := recv.refused_old_tsval refused
          have seen_p : (peerSyn p).isSome = true := by
            rw [← List.take_append_drop i p]
            exact Uniq.peerSyn_isSome_mono _ _ seen
          exact owed_or_answered ok covers over no_close no_abort seen_p inside owed
      · obtain rfl : i = p.length := by omega
        rw [List.getElem?_concat_length] at found
        cases found
        have ordinary : passiveSynRetry a p x = false := by
          unfold passiveSynRetry
          simp [refused]
        refine .inr ?_
        rw [ResetProgress.owedReplies_append, TcpProtoSpec.Replies.owedStep_replyAck _ replies, ordinary]
        exact mem_queueDemand.mpr (.inr rfl)

end TcpProtoSpec.HostCalls
