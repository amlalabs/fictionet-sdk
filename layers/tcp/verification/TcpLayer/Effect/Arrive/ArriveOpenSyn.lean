import FictionetLayerTcp.Groups.arrive_Conn_crossing_syn_ack_arrived
import TcpLayer.Effect.Arrive.Has
import Library

/-! # `Conn::arrive_open_syn`, the one place proofs read it

`arrive_open_syn` handles a SYN that reached the fourth check on an open
connection (RFC 9293 section 3.10.7.4):

- In `SYN-RECEIVED` reopened from `TIME-WAIT` with a saved incarnation
  (`from_tw` and `has_saved = ok true`), the row restores `TIME-WAIT` at
  `self.now` (`restore_time_wait_at`).
- In passive `SYN-RECEIVED` otherwise, the row returns to `LISTEN`
  (`listen_again`).
- In active `SYN-RECEIVED` or any other state (`ArriveOpenSynGuard`), the row
  runs `owe_challenge_ack`. If no ACK is owed, that row is returned. If an ACK
  is owed, a segment with ACK set also checks for a crossed `SYN,ACK`
  (`crossing_syn_ack_arrived`), and `owes` is set to `true`.

`arrive_open_syn_effect` states a run as `ArriveOpenSynRun`. This is the only
file that unfolds `arrive.Conn.arrive_open_syn`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Condition under which `arrive_open_syn` enters the challenge-ACK path:
either the row is not in `SYN-RECEIVED`, or it is an active `SYN-RECEIVED` row
not restoring a saved `TIME-WAIT` incarnation. -/
inductive ArriveOpenSynGuard (self : conn.Conn B E) : Prop
  /-- Any connection state other than `SYN-RECEIVED`. -/
  | not_syn_received (not_syn_recv : self.incarnation.state ≠ conn.State.SynReceived) :
      ArriveOpenSynGuard self
  /-- Active `SYN-RECEIVED` not restoring a saved `TIME-WAIT` incarnation. -/
  | active_syn_received {saved : Bool}
      (syn_recv : self.incarnation.state = conn.State.SynReceived)
      (has_saved : conn.ReopenState.has_saved self.reopen = ok saved)
      (not_restore : ¬ (self.reopen.from_tw = true ∧ saved = true))
      (active : self.incarnation.opened = conn.Opened.Active) :
      ArriveOpenSynGuard self

/-- What a run of `arrive.Conn.arrive_open_syn` produces. -/
inductive ArriveOpenSynRun (self : conn.Conn B E) (seg : arrive.Seg) : conn.Conn B E → Prop
  /-- `SYN-RECEIVED` reopened from `TIME-WAIT` with a saved incarnation: restores
  `TIME-WAIT` at `self.now`. -/
  | restore_time_wait {out : conn.Conn B E}
      (syn_recv : self.incarnation.state = conn.State.SynReceived)
      (from_tw : self.reopen.from_tw = true)
      (has_saved : conn.ReopenState.has_saved self.reopen = ok true)
      (restore : arrive.Conn.restore_time_wait_at iR iM eR eM self self.now = ok out) :
      ArriveOpenSynRun self seg out
  /-- Passive `SYN-RECEIVED` not restoring `TIME-WAIT`: returns to `LISTEN`. -/
  | listen_again {saved : Bool} {out : conn.Conn B E}
      (syn_recv : self.incarnation.state = conn.State.SynReceived)
      (has_saved : conn.ReopenState.has_saved self.reopen = ok saved)
      (not_restore : ¬ (self.reopen.from_tw = true ∧ saved = true))
      (passive : self.incarnation.opened = conn.Opened.Passive)
      (listen : arrive.Conn.listen_again iR iM eR eM self = ok out) :
      ArriveOpenSynRun self seg out
  /-- Challenge-ACK path where `owe_challenge_ack` leaves `ack_owed` false. -/
  | not_owed {self1 : conn.Conn B E}
      (guard : ArriveOpenSynGuard self)
      (owe : conn.Conn.owe_challenge_ack iR iM eR eM self = ok self1)
      (not_owed : self1.incarnation.ack_owed = false) :
      ArriveOpenSynRun self seg self1
  /-- Challenge-ACK path with `ack_owed` true and the segment ACK flag clear:
  sets `owes`. -/
  | owed_no_ack {self1 : conn.Conn B E}
      (guard : ArriveOpenSynGuard self)
      (owe : conn.Conn.owe_challenge_ack iR iM eR eM self = ok self1)
      (owed : self1.incarnation.ack_owed = true)
      (no_ack : (seg.flags &&& arrive.ACK) = 0#u8) :
      ArriveOpenSynRun self seg { self1 with owes := true }
  /-- Challenge-ACK path with `ack_owed` true and the segment ACK flag set:
  checks for a crossed `SYN,ACK`, then sets `owes`. -/
  | owed_ack {self1 self2 : conn.Conn B E}
      (guard : ArriveOpenSynGuard self)
      (owe : conn.Conn.owe_challenge_ack iR iM eR eM self = ok self1)
      (owed : self1.incarnation.ack_owed = true)
      (is_ack : (seg.flags &&& arrive.ACK) ≠ 0#u8)
      (crossing : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self1 seg = ok self2) :
      ArriveOpenSynRun self seg { self2 with owes := true }

private def isSynReceived : conn.State → Bool
  | .SynReceived => true
  | _ => false

private def isPassive : conn.Opened → Bool
  | .Passive => true
  | .Active => false

private theorem isSynReceived_eq_true_iff (s : conn.State) :
    isSynReceived s = true ↔ s = conn.State.SynReceived := by
  cases s <;> simp [isSynReceived]

private theorem isSynReceived_eq_false_iff (s : conn.State) :
    isSynReceived s = false ↔ s ≠ conn.State.SynReceived := by
  cases s <;> simp [isSynReceived]

private theorem isPassive_eq_true_iff (o : conn.Opened) :
    isPassive o = true ↔ o = conn.Opened.Passive := by
  cases o <;> simp [isPassive]

private theorem isPassive_eq_false_iff (o : conn.Opened) :
    isPassive o = false ↔ o = conn.Opened.Active := by
  cases o <;> simp [isPassive]

private theorem state_eta (self : conn.Conn B E) :
    ({ self with incarnation := { self.incarnation with state := self.incarnation.state } } :
      conn.Conn B E) = self := rfl

private theorem state_opened_eta (self : conn.Conn B E) :
    ({ self with incarnation := { self.incarnation with
        state := self.incarnation.state, opened := self.incarnation.opened } } :
      conn.Conn B E) = self := rfl

private def challengeTail (self : conn.Conn B E) (seg : arrive.Seg) : Result (conn.Conn B E) := do
  let self1 ← conn.Conn.owe_challenge_ack iR iM eR eM self
  if self1.incarnation.ack_owed then
    if (seg.flags &&& arrive.ACK) != 0#u8 then
      let self2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self1 seg
      ok { self2 with owes := true }
    else ok { self1 with owes := true }
  else ok self1

private def body (self : conn.Conn B E) (seg : arrive.Seg) : Result (conn.Conn B E) := do
  if isSynReceived self.incarnation.state then
    let saved ← conn.ReopenState.has_saved self.reopen
    if self.reopen.from_tw && saved then
      arrive.Conn.restore_time_wait_at iR iM eR eM self self.now
    else if isPassive self.incarnation.opened then
      arrive.Conn.listen_again iR iM eR eM self
    else
      challengeTail iR iM eR eM self seg
  else
    challengeTail iR iM eR eM self seg

private theorem challenge_tail_eq (self : conn.Conn B E) (seg : arrive.Seg) :
    (do
      let self1 ← conn.Conn.owe_challenge_ack iR iM eR eM self
      if self1.incarnation.ack_owed then
        let b ← arrive.has seg.flags arrive.ACK
        if b then
          let self2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self1 seg
          ok { self2 with owes := true }
        else ok { self1 with owes := true }
      else ok self1) = challengeTail iR iM eR eM self seg := by
  unfold challengeTail
  simp only [TcpLayerHas.has_eq, bind_ok]

private theorem arrive_open_syn_body (self : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.arrive_open_syn iR iM eR eM self seg = body iR iM eR eM self seg := by
  unfold arrive.Conn.arrive_open_syn body
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (self.incarnation.state, isSynReceived self.incarnation.state))).trans ?_
  · cases self.incarnation.state <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair, state_eta]
  by_cases hsr : isSynReceived self.incarnation.state = true
  · simp only [hsr, ↓reduceIte]
    refine congrArg (Std.bind (conn.ReopenState.has_saved self.reopen)) (funext fun b1 => ?_)
    by_cases htw : (self.reopen.from_tw && b1) = true
    · simp only [htw, ↓reduceIte]
    · simp only [htw, Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (fun result => Std.bind result _)
        (?_ : _ = ok (self.incarnation.opened, isPassive self.incarnation.opened))).trans ?_
      · cases self.incarnation.opened <;> rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair, state_opened_eta]
      by_cases hpas : isPassive self.incarnation.opened = true
      · simp only [hpas, ↓reduceIte]
      · simp only [hpas, Bool.false_eq_true, ↓reduceIte]
        exact challenge_tail_eq iR iM eR eM self seg
  · simp only [hsr, Bool.false_eq_true, ↓reduceIte]
    exact challenge_tail_eq iR iM eR eM self seg

private theorem challengeTail_to_run {self out : conn.Conn B E} {seg : arrive.Seg}
    (guard : ArriveOpenSynGuard self)
    (h : challengeTail iR iM eR eM self seg = ok out) :
    ArriveOpenSynRun iR iM eR eM self seg out := by
  unfold challengeTail at h
  obtain ⟨self1, howe, h⟩ := Library.bind_ok_inv h
  cases hack_owed : self1.incarnation.ack_owed
  · simp only [hack_owed, Bool.false_eq_true, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .not_owed guard howe hack_owed
  · simp only [hack_owed, ↓reduceIte] at h
    by_cases hack : (seg.flags &&& arrive.ACK) = 0#u8
    · simp only [hack, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .owed_no_ack guard howe hack_owed hack
    · have hack' : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr hack
      simp only [hack', ↓reduceIte] at h
      obtain ⟨self2, hcross, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .owed_ack guard howe hack_owed hack hcross

private theorem challengeTail_not_owed {self self1 : conn.Conn B E} {seg : arrive.Seg}
    (owe : conn.Conn.owe_challenge_ack iR iM eR eM self = ok self1)
    (not_owed : self1.incarnation.ack_owed = false) :
    challengeTail iR iM eR eM self seg = ok self1 := by
  unfold challengeTail
  simp only [owe, bind_ok, not_owed, Bool.false_eq_true, ↓reduceIte]

private theorem challengeTail_owed_no_ack {self self1 : conn.Conn B E} {seg : arrive.Seg}
    (owe : conn.Conn.owe_challenge_ack iR iM eR eM self = ok self1)
    (owed : self1.incarnation.ack_owed = true)
    (no_ack : (seg.flags &&& arrive.ACK) = 0#u8) :
    challengeTail iR iM eR eM self seg = ok { self1 with owes := true } := by
  unfold challengeTail
  simp only [owe, bind_ok, owed, ↓reduceIte, no_ack, bne_self_eq_false, Bool.false_eq_true]

private theorem challengeTail_owed_ack {self self1 self2 : conn.Conn B E} {seg : arrive.Seg}
    (owe : conn.Conn.owe_challenge_ack iR iM eR eM self = ok self1)
    (owed : self1.incarnation.ack_owed = true)
    (is_ack : (seg.flags &&& arrive.ACK) ≠ 0#u8)
    (crossing : arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self1 seg = ok self2) :
    challengeTail iR iM eR eM self seg = ok { self2 with owes := true } := by
  have hack' : ((seg.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr is_ack
  unfold challengeTail
  simp only [owe, bind_ok, owed, ↓reduceIte, hack', crossing]

private theorem body_of_guard {self : conn.Conn B E} {seg : arrive.Seg}
    (guard : ArriveOpenSynGuard self) :
    body iR iM eR eM self seg = challengeTail iR iM eR eM self seg := by
  unfold body
  match guard with
  | .not_syn_received (not_syn_recv := not_syn_recv) =>
    have hnsr : isSynReceived self.incarnation.state = false :=
      (isSynReceived_eq_false_iff _).mpr not_syn_recv
    simp only [hnsr, Bool.false_eq_true, ↓reduceIte]
  | .active_syn_received (saved := saved) (syn_recv := syn_recv) (has_saved := has_saved)
      (not_restore := not_restore) (active := active) =>
    have hsr : isSynReceived self.incarnation.state = true :=
      (isSynReceived_eq_true_iff _).mpr syn_recv
    have hact : isPassive self.incarnation.opened = false :=
      (isPassive_eq_false_iff _).mpr active
    have hnr : (self.reopen.from_tw && saved) = false :=
      Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true] at h
        exact not_restore h
    simp only [hsr, ↓reduceIte, has_saved, bind_ok, hnr, Bool.false_eq_true, hact]

theorem arrive_open_syn_to_run {self out : conn.Conn B E} {seg : arrive.Seg}
    (h : arrive.Conn.arrive_open_syn iR iM eR eM self seg = ok out) :
    ArriveOpenSynRun iR iM eR eM self seg out := by
  rw [arrive_open_syn_body] at h
  unfold body at h
  cases hsr : isSynReceived self.incarnation.state
  · simp only [hsr, Bool.false_eq_true, ↓reduceIte] at h
    exact challengeTail_to_run iR iM eR eM
      (.not_syn_received ((isSynReceived_eq_false_iff _).mp hsr)) h
  · simp only [hsr, ↓reduceIte] at h
    have synRecv : self.incarnation.state = conn.State.SynReceived :=
      (isSynReceived_eq_true_iff _).mp hsr
    obtain ⟨saved, hsaved, h⟩ := Library.bind_ok_inv h
    by_cases htw : (self.reopen.from_tw && saved) = true
    · simp only [htw, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at htw
      obtain ⟨hfrom, hsavedTrue⟩ := htw
      rw [hsavedTrue] at hsaved
      exact .restore_time_wait synRecv hfrom hsaved h
    · simp only [htw, Bool.false_eq_true, ↓reduceIte] at h
      have notRestore : ¬ (self.reopen.from_tw = true ∧ saved = true) := by
        intro ⟨hfrom, hsavedTrue⟩
        exact htw (by simp [hfrom, hsavedTrue])
      cases hpas : isPassive self.incarnation.opened
      · simp only [hpas, Bool.false_eq_true, ↓reduceIte] at h
        have active : self.incarnation.opened = conn.Opened.Active :=
          (isPassive_eq_false_iff _).mp hpas
        exact challengeTail_to_run iR iM eR eM
          (.active_syn_received synRecv hsaved notRestore active) h
      · simp only [hpas, ↓reduceIte] at h
        have passive : self.incarnation.opened = conn.Opened.Passive :=
          (isPassive_eq_true_iff _).mp hpas
        exact .listen_again synRecv hsaved notRestore passive h

theorem arrive_open_syn_of_run {self out : conn.Conn B E} {seg : arrive.Seg}
    (run : ArriveOpenSynRun iR iM eR eM self seg out) :
    arrive.Conn.arrive_open_syn iR iM eR eM self seg = ok out := by
  rw [arrive_open_syn_body]
  match run with
  | .restore_time_wait (syn_recv := syn_recv) (from_tw := from_tw)
      (has_saved := has_saved) (restore := restore) =>
    unfold body
    have hsr : isSynReceived self.incarnation.state = true :=
      (isSynReceived_eq_true_iff _).mpr syn_recv
    simp only [hsr, ↓reduceIte, has_saved, bind_ok, from_tw, Bool.true_and, restore]
  | .listen_again (saved := saved) (syn_recv := syn_recv) (has_saved := has_saved)
      (not_restore := not_restore) (passive := passive) (listen := hlisten) =>
    unfold body
    have hsr : isSynReceived self.incarnation.state = true :=
      (isSynReceived_eq_true_iff _).mpr syn_recv
    have hpas : isPassive self.incarnation.opened = true :=
      (isPassive_eq_true_iff _).mpr passive
    have hnr : (self.reopen.from_tw && saved) = false :=
      Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true] at h
        exact not_restore h
    simp only [hsr, ↓reduceIte, has_saved, bind_ok, hnr, Bool.false_eq_true, hpas, hlisten]
  | .not_owed (guard := guard) (owe := owe) (not_owed := not_owed) =>
    rw [body_of_guard iR iM eR eM guard]
    exact challengeTail_not_owed iR iM eR eM owe not_owed
  | .owed_no_ack (guard := guard) (owe := owe) (owed := owed) (no_ack := no_ack) =>
    rw [body_of_guard iR iM eR eM guard]
    exact challengeTail_owed_no_ack iR iM eR eM owe owed no_ack
  | .owed_ack (guard := guard) (owe := owe) (owed := owed)
      (is_ack := is_ack) (crossing := crossing) =>
    rw [body_of_guard iR iM eR eM guard]
    exact challengeTail_owed_ack iR iM eR eM owe owed is_ack crossing

/-- The effect lemma of `Conn::arrive_open_syn`. -/
theorem arrive_open_syn_effect (self : conn.Conn B E) (seg : arrive.Seg) (out : conn.Conn B E) :
    arrive.Conn.arrive_open_syn iR iM eR eM self seg = ok out ↔
      ArriveOpenSynRun iR iM eR eM self seg out :=
  ⟨arrive_open_syn_to_run iR iM eR eM, arrive_open_syn_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.arrive_open_syn` produces the same row. -/
theorem ArriveOpenSynRun.det {self : conn.Conn B E} {seg : arrive.Seg}
    {out1 out2 : conn.Conn B E}
    (h1 : ArriveOpenSynRun iR iM eR eM self seg out1)
    (h2 : ArriveOpenSynRun iR iM eR eM self seg out2) : out1 = out2 :=
  Library.ok_inj ((arrive_open_syn_of_run iR iM eR eM h1).symm.trans
    (arrive_open_syn_of_run iR iM eR eM h2))

/-- In `SYN-RECEIVED` reopened from `TIME-WAIT` with a saved incarnation,
`arrive_open_syn` restores `TIME-WAIT` at `self.now`. -/
theorem arrive_open_syn_restore_time_wait_eq (self : conn.Conn B E) (seg : arrive.Seg)
    (syn_recv : self.incarnation.state = conn.State.SynReceived)
    (from_tw : self.reopen.from_tw = true)
    (has_saved : conn.ReopenState.has_saved self.reopen = ok true) :
    arrive.Conn.arrive_open_syn iR iM eR eM self seg =
      arrive.Conn.restore_time_wait_at iR iM eR eM self self.now := by
  rw [arrive_open_syn_body]
  unfold body
  have hsr : isSynReceived self.incarnation.state = true :=
    (isSynReceived_eq_true_iff _).mpr syn_recv
  simp only [hsr, ↓reduceIte, has_saved, bind_ok, from_tw, Bool.true_and]

/-- In passive `SYN-RECEIVED` not restoring `TIME-WAIT`, `arrive_open_syn`
returns the row to `LISTEN`. -/
theorem arrive_open_syn_listen_again_eq (self : conn.Conn B E) (seg : arrive.Seg)
    {saved : Bool}
    (syn_recv : self.incarnation.state = conn.State.SynReceived)
    (has_saved : conn.ReopenState.has_saved self.reopen = ok saved)
    (not_restore : ¬ (self.reopen.from_tw = true ∧ saved = true))
    (passive : self.incarnation.opened = conn.Opened.Passive) :
    arrive.Conn.arrive_open_syn iR iM eR eM self seg =
      arrive.Conn.listen_again iR iM eR eM self := by
  rw [arrive_open_syn_body]
  unfold body
  have hsr : isSynReceived self.incarnation.state = true :=
    (isSynReceived_eq_true_iff _).mpr syn_recv
  have hpas : isPassive self.incarnation.opened = true :=
    (isPassive_eq_true_iff _).mpr passive
  have hnr : (self.reopen.from_tw && saved) = false :=
    Bool.eq_false_iff.mpr fun h => by
      simp only [Bool.and_eq_true] at h
      exact not_restore h
  simp only [hsr, ↓reduceIte, has_saved, bind_ok, hnr, Bool.false_eq_true, hpas]

/-- Outside passive `SYN-RECEIVED` and `TIME-WAIT` restoration, `arrive_open_syn`
runs `owe_challenge_ack` and, if an ACK is owed, sets `owes` after checking for
a crossed `SYN,ACK`. -/
theorem arrive_open_syn_challenge_eq (self : conn.Conn B E) (seg : arrive.Seg)
    (guard : ArriveOpenSynGuard self) :
    arrive.Conn.arrive_open_syn iR iM eR eM self seg =
      (do
        let self1 ← conn.Conn.owe_challenge_ack iR iM eR eM self
        if self1.incarnation.ack_owed then
          if (seg.flags &&& arrive.ACK) != 0#u8 then
            let self2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM self1 seg
            ok { self2 with owes := true }
          else ok { self1 with owes := true }
        else ok self1) := by
  rw [arrive_open_syn_body, body_of_guard iR iM eR eM guard]
  rfl

end TcpEffect
