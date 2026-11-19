import SshRefines.ProcessMessage

/-! # Processing the oldest service packet (RFC 4253 sections 10-11, RFC 4252 sections 5-6)

`process_spec`: `process` is `SshSpec.process` of the view: with nothing in
the inbox nothing changes; otherwise the oldest packet leaves the inbox, a
packet for a higher service before one has started is a protocol error, a
userauth method message after success is ignored, and every other packet
goes through `process_message_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- `ProcessRoom` asks nothing of the inbox. -/
theorem ProcessRoom.inbox {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {p : engine.Inbound B N} (room : ProcessRoom m c s p) (r : ring.Ring (engine.Inbound B N)) :
    ProcessRoom m c { s with inbox := r } p :=
  ⟨⟨room.connection.out, room.connection.notices, room.connection.batch, room.connection.data,
    room.connection.remote⟩, room.transport, fun rq h1 h2 h3 => by
      have a := room.auth rq h1 h2 h3
      exact ⟨a.plans, a.grow, a.materials, a.prompt, a.user, a.password, a.change⟩⟩

/-- `SshSpec.process` with a packet at the head of the inbox: its two guards,
then `processArm`. -/
theorem process_cons (c : SshSpec.Config) (s : SshSpec.State) (p : SshSpec.Inbound)
    (tail : List SshSpec.Inbound) (h : s.inbox = p :: tail) :
    SshSpec.process c s =
      if 80 ≤ p.packet.message.number && (SshSpec.activeService { s with inbox := tail }).isNone
      then SshSpec.disconnect { s with inbox := tail } 2
      else if s.auth.accepted && 50 ≤ p.packet.message.number && p.packet.message.number ≤ 79
      then { s with inbox := tail }
      else processArm c { s with inbox := tail } p := by
  unfold SshSpec.process processArm
  rw [h]
  rfl

/-- RFC 4253 sections 10-11, RFC 4252 sections 5-6: `process` is
`SshSpec.process` of the view. -/
theorem process_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c) (lim : Limits s.settings)
    (laws : Laws bi wi ai m c s.world)
    (room : ∀ p tail, ringList s.inbox = p :: tail → ProcessRoom m c s p) :
    ∃ s', auth.Ssh.process bi wi ai s = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.process c (view m c s) := by
  obtain ⟨r, hpop, hr, hrl⟩ := pop_spec s.inbox _ wf.inbox
  have iv : (view m c s).inbox = (ringList s.inbox).map (inbound m) := rfl
  unfold auth.Ssh.process
  generalize hq : ringList s.inbox = queue at hpop hr room iv
  let s1 : engine.Ssh B W A N M := { s with inbox := r }
  have wf1 : Wf s1 :=
    { wf with inbox := ringWf_of_holds hr, caps := wf.caps.keep rfl rfl rfl rfl rfl hrl rfl rfl }
  cases queue with
  | nil =>
    refine ⟨s1, by simp only [List.head?_nil] at hpop; simp [hpop]; rfl, wf1, ⟨rfl, rfl⟩, ?_⟩
    have pn : SshSpec.process c (view m c s) = view m c s := by
      unfold SshSpec.process; rw [iv]; rfl
    rw [pn]
    change { view m c s with inbox := (ringList r).map (inbound m) } = view m c s
    have e : (view m c s).inbox = List.map (inbound m) ([] : List (engine.Inbound B N)).tail := by
      rw [iv]; rfl
    rw [ringList_of_holds hr, ← e]
  | cons p tail =>
  simp only [List.head?_cons, List.tail_cons] at hpop hr
  have v1 : view m c s1 = { view m c s with inbox := tail.map (inbound m) } := by
    change { view m c s with inbox := (ringList r).map (inbound m) } = _
    rw [ringList_of_holds hr]
  obtain ⟨n, hn, hnv⟩ := number_spec m p.message
  have none := active_is_none_spec bi wi ai m c s1 laws
  obtain ⟨dis, hdis, wdis, kdis, vdis⟩ := disconnect_spec bi wi ai m c s1 wf1 laws
    (room p tail rfl).connection.out (by have := (room p tail rfl).connection.notices; exact
      (by change (ringList s.notices).length < s.notices.slots.val.length; omega))
    engine.PROTOCOL_ERROR
  rw [protocol_error, v1] at vdis
  obtain ⟨s2, h2, wf2, k2, v2⟩ := process_message_spec bi wi ai m c s1 wf1 ag lim laws p hnv
    ((room p tail rfl).inbox r)
  rw [v1] at v2
  have none' : engine.Ssh.active_is_none bi wi ai { s with inbox := r } =
      ok (SshSpec.activeService { view m c s with inbox := tail.map (inbound m) }).isNone := by
    rw [← v1]; exact none
  have numEq : SshSpec.Message.number (inbound m p).packet.message = n.val := hnv.symm
  rw [process_cons c (view m c s) (inbound m p) (tail.map (inbound m)) (by rw [iv]; rfl)]
  have acc : (view m c s).auth.accepted = s.auth.accepted := rfl
  by_cases big : 80 ≤ n.val
  · have n79 : ¬ n.val ≤ 79 := by omega
    cases hnone : (SshSpec.activeService { view m c s with inbox := tail.map (inbound m) }).isNone
    · refine ⟨s2, ?_, wf2, ⟨k2.settings, k2.world⟩, ?_⟩
      · simp [hpop, hn, none', hnone, n79]
        exact h2
      · rw [v2]
        simp [numEq, n79]
    · refine ⟨dis, ?_, wdis, ⟨kdis.settings, kdis.world⟩, ?_⟩
      · simp [hpop, hn, big, none', hnone]
        exact hdis
      · rw [vdis]
        simp [numEq, big]
  · by_cases skip : s.auth.accepted = true ∧ 50 ≤ n.val ∧ n.val ≤ 79
    · obtain ⟨sa, s50, s79⟩ := skip
      refine ⟨s1, ?_, wf1, ⟨rfl, rfl⟩, ?_⟩
      · simp [hpop, hn, big, sa, s50, s79]
        rfl
      · rw [v1]
        simp [numEq, big, acc, sa, s50, s79]
    · refine ⟨s2, ?_, wf2, ⟨k2.settings, k2.world⟩, ?_⟩
      · by_cases sa : s.auth.accepted = true
        · by_cases s50 : 50 ≤ n.val
          · have s79 : ¬ n.val ≤ 79 := fun h => skip ⟨sa, s50, h⟩
            simp [hpop, hn, big, sa, s50, s79]
            exact h2
          · simp [hpop, hn, big, sa, s50]
            exact h2
        · simp [hpop, hn, big, sa]
          exact h2
      · rw [v2]
        by_cases sa : s.auth.accepted = true
        · by_cases s50 : 50 ≤ n.val
          · have s79 : ¬ n.val ≤ 79 := fun h => skip ⟨sa, s50, h⟩
            simp [numEq, big, acc, sa, s50, s79]
          · simp [numEq, big, acc, sa, s50]
        · simp [numEq, big, acc, sa]

end SshRefines

#print axioms SshRefines.process_spec
