import StackProofs.Acceptance.Written.Quiet

/-! # The rules for what goes again, for round trips, and for R1 and R2 -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses

set_option autoImplicit false

namespace StackAccept.Written

open HeldBack (Msg host key agreed)

variable {steps : List Move} {l : Log} {i : Nat}

theorem went_at {x : Tx} (found : sentAt l i = some x) : ∃ m, l[i]? = some (.sent x m) := by
  simp only [sentAt, Option.bind_eq_some_iff] at found
  obtain ⟨e, at_, is⟩ := found
  cases e <;> cases is
  exact ⟨_, at_⟩

theorem at_came {x : Rx} (found : cameAt l i = some x) : ∃ m, l[i]? = some (.received x m) := by
  simp only [cameAt, Option.bind_eq_some_iff] at found
  obtain ⟨e, at_, is⟩ := found
  cases e <;> cases is
  exact ⟨_, at_⟩

theorem at_expired {t : Nat} (found : expiredAt l i = some t) : l[i]? = some (.timerExpired t) := by
  simp only [expiredAt, Option.bind_eq_some_iff] at found
  obtain ⟨e, at_, is⟩ := found
  cases e <;> cases is
  exact at_

theorem at_rtt {r : Nat} (found : rttAt l i = some r) : ∃ t, l[i]? = some (.rtt t r) := by
  simp only [rttAt, Option.bind_eq_some_iff] at found
  obtain ⟨e, at_, is⟩ := found
  cases e <;> cases is
  exact ⟨_, at_⟩

theorem at_report {t : Nat} (found : reportAt l i = some t) : l[i]? = some (.report t .excessiveRetransmission) := by
  simp only [reportAt, Option.bind_eq_some_iff] at found
  obtain ⟨e, at_, is⟩ := found
  split at is <;> cases is
  exact at_

theorem at_advice (found : adviceAt l i = true) : ∃ t, l[i]? = some (.negativeAdvice t) := by
  simp only [adviceAt, Option.any_eq_true] at found
  obtain ⟨e, at_, is⟩ := found
  split at is <;> first | exact ⟨_, at_⟩ | cases is

/-- The octets before `i` of a log cut at `j` are those of the log. -/

theorem take_take {α : Type} {l : List α} {i j : Nat} (le : i ≤ j) : (l.take j).take i = l.take i := by
  rw [List.take_take, Nat.min_eq_left le]

theorem Kept.retransmitTiming (k : Kept l) {delayed : Bool} : RetransmitTimingOkFor tcpEndpointConfig.rto agreed l delayed := by
  intro pe mem
  obtain ⟨i, found, before⟩ := prefix_at mem
  obtain ⟨_, e⟩ := pe
  cases before
  dsimp only at found ⊢
  split
  · rename_i x m
    intro _ y again
    have uses : occupies x.seg y = true := by simp only [retransmits, Bool.and_eq_true] at again; exact again.1.2
    obtain ⟨n, early, out, first, flies, none_⟩ := k.again i (inside found) x (sent_at found) y (mem_octets uses) again
    obtain ⟨t, out⟩ := Option.isSome_iff_exists.mp out
    refine .inr (.inr (.inr (.inr (.inr ⟨n, t, ?_, ?_, ?_, ?_, ?_⟩))))
    · rw [List.length_take]; exact lt_min early (early.trans (inside found))
    · rw [List.getElem?_take_of_lt early]; exact at_expired out
    · rw [take_take early.le]; exact first
    · rw [take_take early.le]; exact flies
    · intro j later short s m' went
      have short : j < i := short.trans_le (List.length_take_le ..)
      rw [List.getElem?_take_of_lt short] at went
      have no := none_ j short later
      rw [sent_at went] at no; cases no
  · trivial

theorem last_trigger {k : Nat} {x : Rx} {m : RecvMore} (came : l[k]? = some (.received x m)) :
    lastTrigger (l.take (k + 1)) = some (k, .received x m) := by
  have is : l.take (k + 1) = l.take k ++ [.received x m] := by rw [List.take_add_one, came]; rfl
  have long : (l.take k).length = k := by rw [List.length_take]; exact min_eq_left (inside came).le
  simp [lastTrigger, is, Entry.isReaction, long]

theorem Kept.rttSamples (k : Kept l) : RttSamplesOk agreed l := by
  intro n t r found
  obtain ⟨some_, x, came, acks, i, early, s, sent, rfl, stream, some_acked, once⟩ :=
    k.sample n (inside found) r (by simp [rttAt, found])
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt some_
  simp only [Nat.zero_add, Nat.add_sub_cancel] at came acks early some_acked once ⊢
  obtain ⟨m, came⟩ := at_came came
  obtain ⟨m', sent⟩ := went_at sent
  refine ⟨n, x, m, by omega, last_trigger came, by simp, ?_⟩
  obtain ⟨y, -, acked⟩ := some_acked
  refine ⟨acks, .inl ⟨i, s, m', early, sent, stream, ⟨y, acked⟩, rfl, ?_⟩⟩
  · intro j below other z m went _ y uses _
    have below : j < n := below.trans_le (List.length_take_le ..)
    rw [List.getElem?_take_of_lt below] at went
    exact once j below other z (sent_at went) y (mem_octets uses)

theorem Kept.rttPerRtt (k : Kept l) : RttPerRttOk agreed l := by
  intro i j s n x m before later _ came _ _ acks _
  obtain ⟨y, _, out, acked⟩ := acks
  rcases k.sampled j (inside came) x (came_at came) later with none_ | ⟨n, short, after, some_⟩
  · simp only [outstanding, Bool.and_eq_true] at out
    obtain ⟨n, small, rfl⟩ := EndpointSatisfiable.inRange32_some out.2
    exact absurd ((none_ n small).symm.trans acked) Bool.false_ne_true
  · obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨t, found⟩ := at_rtt found
    exact ⟨n, before.trans after, short, t, r, found⟩

theorem Told.both {j : Nat} {stall : Nat → Prop} {hit : Nat → Nat → Bool} (told : Told l j stall hit) {i : Nat}
    {x : Tx} {m : SendMore} (sent : l[i]? = some (.sent x m)) (early : i < j) :
    (∃ k t, i < k ∧ k < j ∧ l[k]? = some (.negativeAdvice t)) ∧
      ∃ k t, stall k ∧ hit k t = true ∧ l[k]? = some (.report t .excessiveRetransmission) := by
  obtain ⟨⟨some_, advice⟩, k, -, t, report, stalled, reached_⟩ := told
  obtain ⟨t', advice⟩ := at_advice advice
  refine ⟨⟨j - 1, t', ?_, by omega, advice⟩, k, t, stalled, reached_, at_report report⟩
  refine lt_of_le_of_ne (by omega) fun same => ?_
  rw [same, advice] at sent; cases sent

theorem Kept.r1Ok (k : Kept l) : R1Ok tcpEndpointConfig agreed l := by
  refine ⟨fun i j x m z n y early sent again stream uses stream' uses' _ hit none_ _ => ?_,
    fun i j x m z n early sent again _ probe hit _ _ => ?_⟩
  · obtain ⟨advice, n, t, stall, hit, report⟩ := (k.r1 j (inside again) z (sent_at again) stream' y (mem_octets uses')
      ⟨⟨i, early, by rw [sent_at sent]; exact uses⟩, hit, none_⟩).both sent early
    exact ⟨advice, fun _ _ _ _ _ _ => ⟨n, t, .inl stall, hit, report⟩⟩
  · obtain ⟨advice, n, t, stall, hit, report⟩ := (k.r1Probe j (inside again) z (sent_at again) probe hit).both sent early
    exact ⟨advice, fun _ _ _ _ _ _ => ⟨n, t, stall, hit, report⟩⟩

theorem NotYet.time {r2 : Threshold} {hit : Bool} {count : Nat → Prop} (is : NotYet r2 hit) :
    match r2 with | .count n => count n | .elapsed _ | .timeouts _ | .timeoutsAndElapsed _ _ | .both _ _ => hit = false := by
  cases r2 <;> first | exact is.elim | exact is

theorem Kept.r2Ok (k : Kept l) : R2Ok tcpEndpointConfig agreed l := by
  refine ⟨fun j z n again stream y uses out _ r2 chosen => .inl ?_, fun i t out more y first r2 chosen hit _ => ?_, ?_,
    fun j z n again probe r2 chosen => .inl ?_, fun i t out more r2 chosen hit _ => ?_⟩
  · have := k.r2 j (inside again) z (sent_at again) stream y (mem_octets uses) out r2 chosen
    cases r2 <;> first | exact this.elim | exact this
  · rw [(k.r2Expiry i (inside out) more t (expired_at out)).2 y first r2 chosen] at hit; cases hit
  · intro pe mem
    obtain ⟨i, found, before⟩ := prefix_at mem
    obtain ⟨_, e⟩ := pe
    cases before
    dsimp only at found ⊢
    split
    · intro form
      exact absurd ((k.retryAck i (inside found) _ (sent_at found)).symm.trans form) Bool.false_ne_true
    · trivial
  · have := k.r2Probe j (inside again) z (sent_at again) probe r2 chosen
    cases r2 <;> first | exact this.elim | exact this
  · rcases out with ⟨out, -⟩ | ⟨out, off⟩
    · rw [k.r2ProbeDue i (inside out) more t (by simp [probeDueAt, out]) r2 chosen] at hit; cases hit
    · rw [(k.r2Expiry i (inside out) more t (expired_at out)).1] at off; cases off

theorem Kept.keepAlive (k : Kept l) : KeepAliveOk tcpEndpointConfig agreed l := by
  intro pe mem
  obtain ⟨i, found, before⟩ := prefix_at mem
  obtain ⟨_, e⟩ := pe
  cases before
  dsimp only at found ⊢
  split
  · intro form probe
    exact absurd ((k.noKeepAlive i (inside found) _ (sent_at found) form).symm.trans probe) (by decide)
  · trivial

end StackAccept.Written
