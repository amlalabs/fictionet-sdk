import TcpProtoSpec.ZeroWindow
import TcpProtoSpec.Progress

/-!
# Retransmission on an endless run: the sender that waits forever, and one that resends

"if the retransmission timeout expires on a segment in the retransmission
queue, send the segment at the front of the retransmission queue again"
(RFC 9293 §3.10.8); RFC 6298 §5: the timer runs while data is outstanding (5.1,
5.2, 5.3), and on expiry "(5.4) Retransmit the earliest segment that has not
been acknowledged". Before `RetransmittedInRun`, the only rule that made a
side send anything again was `RetransmittedOnExpiry`, over a complete log
and only after an expiry the log records; over endless runs nothing did.

* `stalledRun` opens the connection, sends five octets, and then sends
  nothing while its timer keeps expiring. Every prefix of its protocol log is
  correct (`stalledRun_valid`), and it is rejected by `RetransmittedInRun`
  (`stalledRun_not_retransmitted`).
* `resendRun` sends the same five octets, which go unacknowledged; one RTO
  later its timer expires and it sends them again, and the peer acknowledges
  them. Every prefix is correct (`resendRun_valid`), the premise holds (the
  octets are outstanding, `resendRun_outstanding`), and it meets
  `RetransmittedInRun` (`resendRun_retransmitted`).
-/

namespace TcpProtoSpec.Retransmission

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow

/-- The five octets again, one second (the initial RTO, RFC 6298 §2.1) after
they first went out. -/
def helloAgain : Tx := tx 1011 (wire lp rp 1001 5001 24 65535 [] [104, 101, 108, 108, 111]) []

/-- The peer's acknowledgment of the five octets, after the retransmission. -/
def helloAckedLate : Rx := rx 1020 (wire rp lp 5001 1006 16 65535 [] []) [] 5001

/-- The open and the five octets: the first three entries of `conn`. -/
def lost : List Event := [.sent openSyn, .received peerSynAck, .sent hello]

/-- The octets sent again, then acknowledged. -/
def resent : List Event := lost ++ [.sent helloAgain, .received helloAckedLate]

theorem lost_eq : lost = conn.take 3 := rfl

theorem evA : EventOk exNet exWireConfig agreed (lost, .sent helloAgain) := by
  have h1 : helloAgain.loc.held = fun _ => false := rfl
  have h2 : helloAgain.seg.sackValues = [] := rfl
  have h3 : helloAgain.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed lost = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem evB : EventOk exNet exWireConfig agreed (lost ++ [.sent helloAgain], .received helloAckedLate) := by
  event_rules []

/-- The retransmission and its acknowledgment form a correct log. -/
theorem resent_valid : ValidTrace exWireCfgOf 0 exNet 0 agreed resent := by
  have hpre : withPrefix resent =
      [([], .sent openSyn), ([.sent openSyn], .received peerSynAck), (conn.take 2, .sent hello),
       (lost, .sent helloAgain), (lost ++ [.sent helloAgain], .received helloAckedLate)] := rfl
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ev1, ev2, evA, evB⟩

/-! ## The runs -/

/-- Open, five octets, then nothing but the retransmission timer expiring
every second. -/
def stalledRun : Nat → Entry Unit
  | 0 => .sent openSyn sendMore
  | 1 => .received peerSynAck recvMore
  | 2 => .sent hello sendMore
  | n + 3 => .timerExpired (1000 * (n + 2))

/-- Open, five octets, the timer's expiry, the five octets again, the
peer's acknowledgment, then RECEIVE calls that find nothing. -/
def resendRun : Nat → Entry Unit
  | 0 => .sent openSyn sendMore
  | 1 => .received peerSynAck recvMore
  | 2 => .sent hello sendMore
  | 3 => .timerExpired 1011
  | 4 => .sent helloAgain sendMore
  | 5 => .received helloAckedLate recvMore
  | n + 6 => .user (1100 + n) (.receive [])

theorem stalled_pre (d : Nat) :
    (List.range (3 + d)).map stalledRun =
      (List.range 3).map stalledRun ++ (List.range d).map (fun j => .timerExpired (1000 * (j + 2))) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 3 + (d + 1) = (3 + d) + 1 by omega, List.range_succ (n := 3 + d), List.map_append, ih,
      List.range_succ (n := d), List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    rw [show 3 + d = d + 3 by omega]
    rfl

theorem resend_pre (d : Nat) :
    (List.range (6 + d)).map resendRun =
      (List.range 6).map resendRun ++ (List.range d).map (fun j => .user (1100 + j) (.receive [])) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 6 + (d + 1) = (6 + d) + 1 by omega, List.range_succ (n := 6 + d), List.map_append, ih,
      List.range_succ (n := d), List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    rw [show 6 + d = d + 6 by omega]
    rfl

theorem proj_stalled (d : Nat) : proj ((List.range (3 + d)).map stalledRun) = lost := by
  rw [stalled_pre]
  simp only [proj, List.filterMap_append, List.filterMap_map]
  have h : List.filterMap (Entry.event? ∘ fun j => (Entry.timerExpired (1000 * (j + 2)) : Entry Unit))
      (List.range d) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [h, List.append_nil]
  rfl

theorem proj_resend (d : Nat) : proj ((List.range (6 + d)).map resendRun) = resent := by
  rw [resend_pre]
  simp only [proj, List.filterMap_append, List.filterMap_map]
  have h : List.filterMap (Entry.event? ∘ fun j => (Entry.user (1100 + j) (.receive []) : Entry Unit))
      (List.range d) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [h, List.append_nil]
  rfl

theorem stalled_time (t : Nat) : ∃ n, t ≤ (stalledRun n).time :=
  ⟨t + 3, by simp only [stalledRun, Entry.time]; omega⟩

theorem resend_time (t : Nat) : ∃ n, t ≤ (resendRun n).time :=
  ⟨t + 6, by simp only [resendRun, Entry.time]; omega⟩

/-- A prefix of the protocol log of `resendRun` is a prefix of `resent`. -/
theorem proj_resend_take (n : Nat) : ∃ m, proj ((List.range n).map resendRun) = resent.take m := by
  rcases Nat.lt_or_ge n 6 with h | h
  · rcases n with _ | _ | _ | _ | _ | _ | n
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨5, by rw [proj_resend]; rfl⟩

/-- Every prefix of `resendRun` is a correct protocol log. -/
theorem resendRun_valid (n : Nat) :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (proj ((List.range n).map resendRun)) := by
  obtain ⟨m, hm⟩ := proj_resend_take n
  rw [hm]
  exact Progress.validTrace_take m resent_valid

/-- Every prefix of `stalledRun` is a correct protocol log. -/
theorem stalledRun_valid (n : Nat) :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (proj ((List.range n).map stalledRun)) := by
  have hl : ValidTrace exWireCfgOf 0 exNet 0 agreed lost := by
    rw [lost_eq]; exact Progress.validTrace_take 3 conn_valid
  rcases Nat.lt_or_ge n 3 with h | h
  · have : proj ((List.range n).map stalledRun) = lost.take n := by
      rcases n with _ | _ | _ | n
      · rfl
      · rfl
      · rfl
      · omega
    rw [this]
    exact Progress.validTrace_take n hl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [proj_stalled]
    exact hl

/-! ## The do-nothing sender is rejected -/

/-- **The sender that waits forever.** `stalledRun` has five octets
outstanding from its third entry on, its timer keeps expiring, and it never
sends them again; they are never acknowledged and the connection never
ends. `RetransmittedInRun` rejects it. -/
theorem stalledRun_not_retransmitted : ¬RetransmittedInRun agreed stalledRun := by
  intro h
  have hout : earliestOutstanding agreed (proj ((List.range 3).map stalledRun)) = some 1001 := by
    decide +kernel
  rcases h stalled_time 3 1001 hout with ⟨k, x, m, hk, hr, -⟩ | ⟨k, hk, ho⟩ | ⟨k, hk, he⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 3 + d = d + 3 by omega] at hr
    cases hr
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [proj_stalled] at ho
    exact absurd ho (by decide +kernel)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [proj_stalled] at he
    exact absurd he (by decide +kernel)

/-- Before `RetransmittedInRun`, `stalledRun` met the other rules over
endless runs: it has nothing queued that the application gave SEND
(`NoIndefiniteBuffering`, MUST-60), and the peer's window is open
(`ZeroWindowProbed`, MUST-35, MUST-36). -/
theorem stalledRun_other_rules (cfg : EndpointConfig) :
    NoIndefiniteBuffering cfg exNet agreed stalledRun ∧ ZeroWindowProbed agreed stalledRun := by
  have hss : ∀ n, sendStream ((List.range n).map stalledRun) = [] := by
    intro n
    unfold sendStream
    rw [List.filterMap_eq_nil_iff.mpr]
    · rfl
    · intro e he
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
      rcases j with _ | _ | _ | j <;> rfl
  refine ⟨fun _ _ n hq => ?_, fun _ n ⟨b, hb⟩ _ => ?_⟩
  · exfalso
    simp only [queued, written, hss n] at hq
    simp at hq
  · exfalso
    rcases Nat.lt_or_ge n 3 with h | h
    · rcases n with _ | _ | _ | n
      · have h0 : peerAckWindow agreed (proj ((List.range 0).map stalledRun)) = none := by decide +kernel
        rw [h0] at hb; cases hb
      · have h0 : peerAckWindow agreed (proj ((List.range 1).map stalledRun)) = none := by decide +kernel
        rw [h0] at hb; cases hb
      · have h0 : peerAckWindow agreed (proj ((List.range 2).map stalledRun)) = some (1001, 65535) := by
          decide +kernel
        rw [h0] at hb; cases hb
      · omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [proj_stalled] at hb
      have h0 : peerAckWindow agreed lost = some (1001, 65535) := by decide +kernel
      rw [h0] at hb; cases hb

/-! ## The sender that resends -/

/-- The premise of `RetransmittedInRun` holds in `resendRun`: after the
five octets go out, SND.UNA (1001) is outstanding. -/
theorem resendRun_outstanding :
    earliestOutstanding agreed (proj ((List.range 3).map resendRun)) = some 1001 := by
  decide +kernel

/-- **Satisfiable.** `resendRun` meets `RetransmittedInRun`: its SYN is
acknowledged by the <SYN,ACK>, and its five octets, outstanding after the
first transmission, are sent again when the timer expires and then
acknowledged. -/
theorem resendRun_retransmitted : RetransmittedInRun agreed resendRun := by
  intro _ n y hy
  rcases Nat.lt_or_ge n 6 with h | h
  · rcases n with _ | _ | _ | _ | _ | _ | n
    · have h0 : earliestOutstanding agreed (proj ((List.range 0).map resendRun)) = none := by
        decide +kernel
      rw [h0] at hy; cases hy
    · -- the SYN is outstanding until the <SYN,ACK> acknowledges it
      have : y = 1000 := by
        have h1 : earliestOutstanding agreed (proj ((List.range 1).map resendRun)) = some 1000 := by
          decide +kernel
        rw [h1] at hy; exact (Option.some.inj hy).symm
      subst this
      exact Or.inr (Or.inl ⟨2, by omega, by decide +kernel⟩)
    · have h0 : earliestOutstanding agreed (proj ((List.range 2).map resendRun)) = none := by
        decide +kernel
      rw [h0] at hy; cases hy
    · have : y = 1001 := by
        rw [resendRun_outstanding] at hy; exact (Option.some.inj hy).symm
      subst this
      exact Or.inl ⟨4, helloAgain, sendMore, by omega, rfl, by decide +kernel, by decide +kernel⟩
    · have : y = 1001 := by
        have h1 : earliestOutstanding agreed (proj ((List.range 4).map resendRun)) = some 1001 := by
          decide +kernel
        rw [h1] at hy; exact (Option.some.inj hy).symm
      subst this
      exact Or.inl ⟨4, helloAgain, sendMore, by omega, rfl, by decide +kernel, by decide +kernel⟩
    · have : y = 1001 := by
        have h1 : earliestOutstanding agreed (proj ((List.range 5).map resendRun)) = some 1001 := by
          decide +kernel
        rw [h1] at hy; exact (Option.some.inj hy).symm
      subst this
      exact Or.inr (Or.inl ⟨6, by omega, by decide +kernel⟩)
    · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [proj_resend] at hy
    have h0 : earliestOutstanding agreed resent = none := by decide +kernel
    rw [h0] at hy; cases hy

#print axioms resent_valid
#print axioms stalledRun_valid
#print axioms stalledRun_not_retransmitted
#print axioms stalledRun_other_rules
#print axioms resendRun_valid
#print axioms resendRun_retransmitted

end TcpProtoSpec.Retransmission
